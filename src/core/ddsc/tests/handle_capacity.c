/*
 * Copyright(c) 2026 MixFlit
 *
 * This program and the accompanying materials are made available under the
 * terms of the Eclipse Public License v. 2.0 which is available at
 * http://www.eclipse.org/legal/epl-2.0, or the Eclipse Distribution License
 * v. 1.0 which is available at
 * http://www.eclipse.org/org/documents/edl-v10.php.
 *
 * SPDX-License-Identifier: EPL-2.0 OR BSD-3-Clause
 */

/* ハンドルの参照数・pin 数の上限まわりのテスト（fsi のバックポート）
 *
 * fsi-0.10.5 には上流 e3511d1「Allow more children per entity」を取り込み、
 * dds_handle_link.cnt_flags を 32bit から uintptr_t（64bit）に広げた。
 * 0.10.5 の元の割り当ては refc 14bit（上限 16383）・pin 12bit（上限 4095）で、
 * 1 つの親に 16384 個目の子を作ると refc がフラグのビットへ桁あふれし、
 * dds_handles.c の assert で abort していた（MixFlit で 1 つの fleet adapter に
 * 多数台を収めたときのクラッシュの根本原因）。
 *
 * 64bit の割り当て（dds_handles.c / dds__handles.h）:
 *   bit 63..58  フラグ（CLOSING, DELETE_DEFERRED, PENDING, IMPLICIT, ALLOW_CHILDREN, NO_USER_ACCESS）
 *   bit 49..24  refc（26bit、上限 67108863）
 *   bit 23..0   pin（24bit、上限 16777215）
 *
 * ここでは
 *   - dds__handles.h に足したポインタ幅の atomic 演算（シム）の戻り値と幅
 *   - 単体のハンドルで、旧上限（refc 16383 / pin 4095）の前後と新しい上限ちょうどで
 *     フラグが壊れないこと
 *   - 公開 API で、1 つの participant に 16384 個超の子を作る・作って消すを
 *     16384 回超繰り返す・複数スレッドで同時に作って消す、のあとに参照数が元に戻ること
 *   - 1 つの topic に 16384 個超の writer を付けても、topic の削除の振る舞いが
 *     writer 1 個のときと同じであること
 * を確かめる。
 */
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

#include "dds/dds.h"
#include "CUnit/Test.h"
#include "RoundTrip.h"

#include "dds/ddsrt/atomics.h"
#include "dds/ddsrt/arch.h"
#include "dds/ddsrt/threads.h"
#include "dds/ddsrt/heap.h"

#include "dds__handles.h"
#include "dds__types.h"

#if DDSRT_64BIT
#define T_REFCOUNT_SHIFT 24
#define T_REFCOUNT_MAX   UINT64_C(0x3ffffff)
#define T_PINCOUNT_MASK  UINT64_C(0xffffff)
#else
#define T_REFCOUNT_SHIFT 10
#define T_REFCOUNT_MAX   UINT32_C(0xffff)
#define T_PINCOUNT_MASK  UINT32_C(0x3ff)
#endif

#define T_FLAGS_MASK (HDL_FLAG_CLOSING | HDL_FLAG_DELETE_DEFERRED | HDL_FLAG_PENDING | \
                      HDL_FLAG_IMPLICIT | HDL_FLAG_ALLOW_CHILDREN | HDL_FLAG_NO_USER_ACCESS)

/* 0.10.5 の元の割り当ての上限 */
#define OLD_REFCOUNT_MAX 16383u
#define OLD_PINCOUNT_MAX 4095u

/* 外へ発見のパケットを出さないドメイン（コンテナを共有する他のテストと混線しない） */
#define TEST_DOMAIN 68
static const char *quiet_config =
  "<General><AllowMulticast>false</AllowMulticast></General>"
  "<Discovery><ParticipantIndex>none</ParticipantIndex><Peers></Peers></Discovery>";

static uintptr_t cf_of (const struct dds_handle_link *link)
{
  return ddsrt_atomic_ldptr (&((struct dds_handle_link *) link)->cnt_flags);
}
static uint64_t refc_of (uintptr_t cf) { return (uint64_t) ((cf & ~T_FLAGS_MASK) >> T_REFCOUNT_SHIFT); }
static uint64_t pinc_of (uintptr_t cf) { return (uint64_t) (cf & T_PINCOUNT_MASK); }
static uintptr_t flags_of (uintptr_t cf) { return cf & T_FLAGS_MASK; }

static dds_entity_t create_quiet_participant (void)
{
  dds_entity_t dom = dds_create_domain (TEST_DOMAIN, quiet_config);
  CU_ASSERT_FATAL (dom > 0 || dom == DDS_RETCODE_PRECONDITION_NOT_MET);
  dds_entity_t pp = dds_create_participant (TEST_DOMAIN, NULL, NULL);
  CU_ASSERT_FATAL (pp > 0);
  return pp;
}

/* entity の cnt_flags を読む（pin して読み、pin を外す。読んだ値から自分の pin 1 を引く） */
static uintptr_t entity_cf (dds_entity_t e)
{
  struct dds_handle_link *link;
  CU_ASSERT_FATAL (dds_handle_pin (e, &link) == DDS_RETCODE_OK);
  uintptr_t cf = cf_of (link) - 1u;
  dds_handle_unpin (link);
  return cf;
}

/* ---------------------------------------------------------------------------
 * dds__handles.h のシム（ポインタ幅の atomic 演算）
 * ------------------------------------------------------------------------- */
CU_Test (ddsc_handle_capacity, atomic_ptr_shim_returns_and_width)
{
  /* 正常系: incptr_nv / decptr_nv は新しい値、orptr_ov は古い値を返し、
     addptr / andptr は 32bit を超えるビットも落とさない */
  ddsrt_atomic_uintptr_t x = DDSRT_ATOMIC_UINTPTR_INIT (0);
  CU_ASSERT_EQUAL (ddsrt_atomic_incptr_nv (&x), 1u);
  CU_ASSERT_EQUAL (ddsrt_atomic_incptr_nv (&x), 2u);
  CU_ASSERT_EQUAL (ddsrt_atomic_decptr_nv (&x), 1u);
  CU_ASSERT_EQUAL (ddsrt_atomic_decptr_nv (&x), 0u);
  /* 境界: 0 から 1 引くと全ビット 1（符号なしの折り返し） */
  CU_ASSERT_EQUAL (ddsrt_atomic_decptr_nv (&x), UINTPTR_MAX);
  ddsrt_atomic_stptr (&x, 0);

  ddsrt_atomic_addptr (&x, (uintptr_t) 0x1000000u);
  CU_ASSERT_EQUAL (ddsrt_atomic_ldptr (&x), (uintptr_t) 0x1000000u);
#if DDSRT_64BIT
  ddsrt_atomic_addptr (&x, UINT64_C(1) << 40);
  CU_ASSERT_EQUAL (ddsrt_atomic_ldptr (&x), (UINT64_C(1) << 40) | UINT64_C(0x1000000));
  ddsrt_atomic_andptr (&x, ~(UINT64_C(1) << 40));
  CU_ASSERT_EQUAL (ddsrt_atomic_ldptr (&x), (uintptr_t) 0x1000000u);
#endif
  CU_ASSERT_EQUAL (ddsrt_atomic_orptr_ov (&x, HDL_FLAG_CLOSING), (uintptr_t) 0x1000000u);
  CU_ASSERT_EQUAL (ddsrt_atomic_ldptr (&x), HDL_FLAG_CLOSING | (uintptr_t) 0x1000000u);
  /* or を 2 回しても値は同じ（古い値にはもうフラグが立っている） */
  CU_ASSERT_EQUAL (ddsrt_atomic_orptr_ov (&x, HDL_FLAG_CLOSING), HDL_FLAG_CLOSING | (uintptr_t) 0x1000000u);
  ddsrt_atomic_andptr (&x, ~HDL_FLAG_CLOSING);
  CU_ASSERT_EQUAL (ddsrt_atomic_ldptr (&x), (uintptr_t) 0x1000000u);
}

CU_Test (ddsc_handle_capacity, flag_bits_do_not_overlap_counters)
{
  /* 正常系: フラグのビットは refc・pin の範囲と重ならず、互いにも重ならない */
  const uintptr_t counters = (T_REFCOUNT_MAX << T_REFCOUNT_SHIFT) | T_PINCOUNT_MASK;
  CU_ASSERT_EQUAL (counters & T_FLAGS_MASK, 0u);
  const uintptr_t flags[] = { HDL_FLAG_CLOSING, HDL_FLAG_DELETE_DEFERRED, HDL_FLAG_PENDING,
                              HDL_FLAG_IMPLICIT, HDL_FLAG_ALLOW_CHILDREN, HDL_FLAG_NO_USER_ACCESS };
  uintptr_t acc = 0;
  for (size_t i = 0; i < sizeof (flags) / sizeof (flags[0]); i++)
  {
    CU_ASSERT_EQUAL (flags[i] & (flags[i] - 1), 0u); /* 1 ビットだけ */
    CU_ASSERT_EQUAL (acc & flags[i], 0u);
    acc |= flags[i];
  }
#if DDSRT_64BIT
  CU_ASSERT_EQUAL (sizeof (uintptr_t), 8u);
  /* 新しい上限は旧上限より大きい */
  CU_ASSERT (T_REFCOUNT_MAX > OLD_REFCOUNT_MAX);
  CU_ASSERT (T_PINCOUNT_MASK > OLD_PINCOUNT_MAX);
#endif
}

/* ---------------------------------------------------------------------------
 * 単体のハンドル（dds_handle_create / add_ref / pin）
 * ------------------------------------------------------------------------- */
struct standalone {
  dds_entity_t pp; /* ハンドルサーバーを生かしておくため */
  struct dds_handle_link link;
  dds_handle_t hdl;
};

static void standalone_init (struct standalone *s)
{
  s->pp = create_quiet_participant ();
  memset (&s->link, 0, sizeof (s->link));
  s->hdl = dds_handle_create (&s->link, false, true, true);
  CU_ASSERT_FATAL (s->hdl > 0);
  /* 作った直後: PENDING | ALLOW_CHILDREN、refc 1（ハンドル自身）、pin 1 */
  uintptr_t cf = cf_of (&s->link);
  CU_ASSERT_EQUAL_FATAL (flags_of (cf), HDL_FLAG_PENDING | HDL_FLAG_ALLOW_CHILDREN);
  CU_ASSERT_EQUAL_FATAL (refc_of (cf), 1u);
  CU_ASSERT_EQUAL_FATAL (pinc_of (cf), 1u);
  dds_handle_unpend (&s->link);
  cf = cf_of (&s->link);
  CU_ASSERT_EQUAL_FATAL (flags_of (cf), HDL_FLAG_ALLOW_CHILDREN);
  CU_ASSERT_EQUAL_FATAL (pinc_of (cf), 0u);
}

static void standalone_fini (struct standalone *s)
{
  /* 消す手順: pin → close（CLOSING）→ 最後の参照を落とす → close_wait → delete */
  struct dds_handle_link *l;
  CU_ASSERT_FATAL (dds_handle_pin (s->hdl, &l) == DDS_RETCODE_OK);
  CU_ASSERT_FATAL (l == &s->link);
  CU_ASSERT_FALSE (dds_handle_close (&s->link)); /* refc 1 が残っているので false */
  CU_ASSERT_TRUE (dds_handle_is_closed (&s->link));
  CU_ASSERT_TRUE (dds_handle_drop_ref (&s->link)); /* 0 になった */
  dds_handle_close_wait (&s->link);
  CU_ASSERT_EQUAL (dds_handle_delete (&s->link), DDS_RETCODE_OK);
  /* 消したハンドルはもう pin できない */
  CU_ASSERT_EQUAL (dds_handle_pin (s->hdl, &l), DDS_RETCODE_BAD_PARAMETER);
  CU_ASSERT_EQUAL (dds_delete (s->pp), DDS_RETCODE_OK);
}

static void add_refs (struct dds_handle_link *link, uint64_t n)
{
  for (uint64_t i = 0; i < n; i++)
    dds_handle_add_ref (link);
}

static void drop_refs (struct dds_handle_link *link, uint64_t n)
{
  for (uint64_t i = 0; i < n; i++)
    (void) dds_handle_drop_ref (link);
}

CU_Test (ddsc_handle_capacity, refcount_around_old_14bit_limit, .timeout = 30)
{
  /* 境界: refc を旧上限 16383 ちょうど・16384（旧上限 +1）・16385 にしても
     フラグは ALLOW_CHILDREN のまま、refc は正しく数え、pin・参照の判定も正しい */
  struct standalone s;
  standalone_init (&s);
  const uint64_t targets[] = { OLD_REFCOUNT_MAX, OLD_REFCOUNT_MAX + 1, OLD_REFCOUNT_MAX + 2, 20000 };
  uint64_t cur = 1;
  for (size_t i = 0; i < sizeof (targets) / sizeof (targets[0]); i++)
  {
    add_refs (&s.link, targets[i] - cur);
    cur = targets[i];
    uintptr_t cf = cf_of (&s.link);
    CU_ASSERT_EQUAL (flags_of (cf), HDL_FLAG_ALLOW_CHILDREN);
    CU_ASSERT_EQUAL (refc_of (cf), cur);
    CU_ASSERT_EQUAL (pinc_of (cf), 0u);
    CU_ASSERT_FALSE (dds_handle_is_closed (&s.link));
    CU_ASSERT_FALSE (dds_handle_is_not_refd (&s.link));
    /* ハンドルとして引ける（PENDING・CLOSING に化けていない） */
    struct dds_handle_link *l;
    CU_ASSERT_EQUAL (dds_handle_pin (s.hdl, &l), DDS_RETCODE_OK);
    dds_handle_unpin (l);
  }
  /* 逆順に落とす: 旧上限をまたいで 1 まで戻る */
  drop_refs (&s.link, cur - 1);
  uintptr_t cf = cf_of (&s.link);
  CU_ASSERT_EQUAL (flags_of (cf), HDL_FLAG_ALLOW_CHILDREN);
  CU_ASSERT_EQUAL (refc_of (cf), 1u);
  CU_ASSERT_FALSE (dds_handle_is_not_refd (&s.link));
  standalone_fini (&s);
}

#if DDSRT_64BIT
CU_Test (ddsc_handle_capacity, refcount_at_new_26bit_limit, .timeout = 120)
{
  /* 境界: refc を新しい上限 67108863 ちょうどにしても、フラグと pin は壊れない。
     pin も 1 つ足せる（refc の最上位のすぐ下の pin 領域を侵さない） */
  struct standalone s;
  standalone_init (&s);
  add_refs (&s.link, T_REFCOUNT_MAX - 1);
  uintptr_t cf = cf_of (&s.link);
  CU_ASSERT_EQUAL (flags_of (cf), HDL_FLAG_ALLOW_CHILDREN);
  CU_ASSERT_EQUAL (refc_of (cf), T_REFCOUNT_MAX);
  CU_ASSERT_EQUAL (pinc_of (cf), 0u);
  struct dds_handle_link *l;
  CU_ASSERT_EQUAL (dds_handle_pin (s.hdl, &l), DDS_RETCODE_OK);
  cf = cf_of (&s.link);
  CU_ASSERT_EQUAL (refc_of (cf), T_REFCOUNT_MAX);
  CU_ASSERT_EQUAL (pinc_of (cf), 1u);
  dds_handle_unpin (l);
  drop_refs (&s.link, T_REFCOUNT_MAX - 1);
  cf = cf_of (&s.link);
  CU_ASSERT_EQUAL (refc_of (cf), 1u);
  CU_ASSERT_EQUAL (flags_of (cf), HDL_FLAG_ALLOW_CHILDREN);
  standalone_fini (&s);
}

CU_Test (ddsc_handle_capacity, pincount_around_old_12bit_limit_and_new_limit, .timeout = 120)
{
  /* 境界: pin を旧上限 4095・4096（旧上限 +1）・新しい上限 16777215 ちょうどにしても、
     refc（1）とフラグは変わらない。全部外すと 0 に戻る */
  struct standalone s;
  standalone_init (&s);
  struct dds_handle_link *l;
  for (uint32_t i = 0; i < OLD_PINCOUNT_MAX + 1; i++)
    CU_ASSERT_EQUAL_FATAL (dds_handle_pin (s.hdl, &l), DDS_RETCODE_OK);
  uintptr_t cf = cf_of (&s.link);
  CU_ASSERT_EQUAL (pinc_of (cf), OLD_PINCOUNT_MAX + 1);
  CU_ASSERT_EQUAL (refc_of (cf), 1u);
  CU_ASSERT_EQUAL (flags_of (cf), HDL_FLAG_ALLOW_CHILDREN);

  /* 残りは repin（ロックを取らない）で新しい上限まで */
  for (uint64_t i = OLD_PINCOUNT_MAX + 1; i < T_PINCOUNT_MASK; i++)
    dds_handle_repin (&s.link);
  cf = cf_of (&s.link);
  CU_ASSERT_EQUAL (pinc_of (cf), T_PINCOUNT_MASK);
  CU_ASSERT_EQUAL (refc_of (cf), 1u);
  CU_ASSERT_EQUAL (flags_of (cf), HDL_FLAG_ALLOW_CHILDREN);

  for (uint64_t i = 0; i < T_PINCOUNT_MASK; i++)
    dds_handle_unpin (&s.link);
  cf = cf_of (&s.link);
  CU_ASSERT_EQUAL (pinc_of (cf), 0u);
  CU_ASSERT_EQUAL (refc_of (cf), 1u);
  CU_ASSERT_EQUAL (flags_of (cf), HDL_FLAG_ALLOW_CHILDREN);
  standalone_fini (&s);
}
#endif

/* ---------------------------------------------------------------------------
 * 公開 API: participant の子
 * ------------------------------------------------------------------------- */
#define MANY_CHILDREN 17000 /* 旧上限 16383 を超える */

CU_Test (ddsc_handle_capacity, participant_with_more_than_16384_children, .timeout = 120)
{
  /* 境界: 1 つの participant に publisher を 17000 個作れて、数は正しく、
     途中の 1 個を消すと 16999 個、participant を消すと全部消える */
  dds_entity_t pp = create_quiet_participant ();
  const uintptr_t cf0 = entity_cf (pp);
  dds_entity_t *pubs = ddsrt_malloc (MANY_CHILDREN * sizeof (*pubs));
  for (int i = 0; i < MANY_CHILDREN; i++)
  {
    pubs[i] = dds_create_publisher (pp, NULL, NULL);
    CU_ASSERT_FATAL (pubs[i] > 0);
  }
  CU_ASSERT_EQUAL (dds_get_children (pp, NULL, 0), MANY_CHILDREN);
  uintptr_t cf = entity_cf (pp);
  CU_ASSERT_EQUAL (flags_of (cf), flags_of (cf0));
  CU_ASSERT_EQUAL (refc_of (cf), refc_of (cf0) + MANY_CHILDREN);

  /* 旧上限ちょうどの位置の子を消す */
  CU_ASSERT_EQUAL (dds_delete (pubs[OLD_REFCOUNT_MAX]), DDS_RETCODE_OK);
  CU_ASSERT_EQUAL (dds_get_children (pp, NULL, 0), MANY_CHILDREN - 1);
  CU_ASSERT_EQUAL (refc_of (entity_cf (pp)), refc_of (cf0) + MANY_CHILDREN - 1);
  /* 消した子の親は引けない、残りの子の親は pp */
  CU_ASSERT_EQUAL (dds_get_parent (pubs[OLD_REFCOUNT_MAX]), DDS_RETCODE_BAD_PARAMETER);
  CU_ASSERT_EQUAL (dds_get_parent (pubs[MANY_CHILDREN - 1]), pp);

  CU_ASSERT_EQUAL (dds_delete (pp), DDS_RETCODE_OK);
  CU_ASSERT_EQUAL (dds_get_parent (pubs[0]), DDS_RETCODE_BAD_PARAMETER);
  CU_ASSERT_EQUAL (dds_get_parent (pubs[MANY_CHILDREN - 1]), DDS_RETCODE_BAD_PARAMETER);
  ddsrt_free (pubs);
}

CU_Test (ddsc_handle_capacity, create_delete_churn_more_than_16384_times, .timeout = 120)
{
  /* 境界: 作って消すを 20000 回（2^14 超）繰り返しても、participant の
     refc・フラグ・子の数は最初と同じに戻る（数え漏れ・二重に引くことがない） */
  dds_entity_t pp = create_quiet_participant ();
  const uintptr_t cf0 = entity_cf (pp);
  for (int i = 0; i < 20000; i++)
  {
    dds_entity_t pub = dds_create_publisher (pp, NULL, NULL);
    CU_ASSERT_FATAL (pub > 0);
    dds_entity_t gc = dds_create_guardcondition (pp);
    CU_ASSERT_FATAL (gc > 0);
    CU_ASSERT_EQUAL_FATAL (dds_delete (pub), DDS_RETCODE_OK);
    CU_ASSERT_EQUAL_FATAL (dds_delete (gc), DDS_RETCODE_OK);
  }
  const uintptr_t cf1 = entity_cf (pp);
  CU_ASSERT_EQUAL (cf1, cf0);
  CU_ASSERT_EQUAL (dds_get_children (pp, NULL, 0), 0);
  CU_ASSERT_EQUAL (dds_delete (pp), DDS_RETCODE_OK);
}

struct churn_arg {
  dds_entity_t pp;
  int iterations;
  int keep;          /* 最後に残す子の数 */
  ddsrt_atomic_uint32_t *failures;
};

static uint32_t churn_thread (void *varg)
{
  struct churn_arg *arg = varg;
  for (int i = 0; i < arg->iterations; i++)
  {
    dds_entity_t pub = dds_create_publisher (arg->pp, NULL, NULL);
    if (pub <= 0)
      ddsrt_atomic_inc32 (arg->failures);
    else if (i >= arg->iterations - arg->keep)
      continue; /* 残す */
    else if (dds_delete (pub) != DDS_RETCODE_OK)
      ddsrt_atomic_inc32 (arg->failures);
  }
  return 0;
}

CU_Test (ddsc_handle_capacity, concurrent_create_delete_on_one_participant, .timeout = 180)
{
  /* 同時: 4 スレッドが同じ participant に作って消すを 6000 回ずつ（計 24000 回）行い、
     各スレッドが最後の 100 個を残す。残った子は 400 個ちょうど、refc は 400 だけ増え、
     フラグは変わらない */
  dds_entity_t pp = create_quiet_participant ();
  const uintptr_t cf0 = entity_cf (pp);
  ddsrt_atomic_uint32_t failures = DDSRT_ATOMIC_UINT32_INIT (0);
  enum { NTHREADS = 4 };
  struct churn_arg args[NTHREADS];
  ddsrt_thread_t tids[NTHREADS];
  for (int i = 0; i < NTHREADS; i++)
  {
    args[i] = (struct churn_arg) { .pp = pp, .iterations = 6000, .keep = 100, .failures = &failures };
    ddsrt_threadattr_t attr;
    ddsrt_threadattr_init (&attr);
    char name[16];
    snprintf (name, sizeof (name), "churn%d", i);
    CU_ASSERT_FATAL (ddsrt_thread_create (&tids[i], name, &attr, churn_thread, &args[i]) == DDS_RETCODE_OK);
  }
  for (int i = 0; i < NTHREADS; i++)
    CU_ASSERT_FATAL (ddsrt_thread_join (tids[i], NULL) == DDS_RETCODE_OK);
  CU_ASSERT_EQUAL (ddsrt_atomic_ld32 (&failures), 0u);
  CU_ASSERT_EQUAL (dds_get_children (pp, NULL, 0), NTHREADS * 100);
  const uintptr_t cf1 = entity_cf (pp);
  CU_ASSERT_EQUAL (flags_of (cf1), flags_of (cf0));
  CU_ASSERT_EQUAL (refc_of (cf1), refc_of (cf0) + NTHREADS * 100);
  CU_ASSERT_EQUAL (pinc_of (cf1), pinc_of (cf0));
  CU_ASSERT_EQUAL (dds_delete (pp), DDS_RETCODE_OK);
}


/* ---------------------------------------------------------------------------
 * 公開 API: topic の参照（writer）と publisher の子
 * ------------------------------------------------------------------------- */
struct topic_case {
  int pub_children;                  /* publisher の子（writer）の数 */
  uint64_t topic_refc_with_writers;  /* writer が付いているときの topic の refc */
  uint64_t topic_refc_alone;         /* writer を付ける前の topic の refc */
  dds_return_t delete_topic_rc;      /* writer が付いている間に topic を消した結果 */
  dds_return_t second_delete_rc;     /* もう 1 回消した結果（遅延中） */
  dds_return_t writer_after_delete;  /* 遅延中の topic に writer を作った結果 */
  dds_entity_t found_after;          /* writer を全部消したあとに同じ名前を探した結果 */
};

static void run_topic_case (int nwriters, struct topic_case *out)
{
  dds_entity_t pp = create_quiet_participant ();
  dds_entity_t tp = dds_create_topic (pp, &RoundTripModule_DataType_desc, "handle_capacity_topic", NULL, NULL);
  CU_ASSERT_FATAL (tp > 0);
  out->topic_refc_alone = refc_of (entity_cf (tp));
  dds_entity_t pub = dds_create_publisher (pp, NULL, NULL);
  CU_ASSERT_FATAL (pub > 0);
  dds_entity_t *wrs = ddsrt_malloc ((size_t) nwriters * sizeof (*wrs));
  for (int i = 0; i < nwriters; i++)
  {
    wrs[i] = dds_create_writer (pub, tp, NULL, NULL);
    CU_ASSERT_FATAL (wrs[i] > 0);
  }
  out->pub_children = dds_get_children (pub, NULL, 0);
  out->topic_refc_with_writers = refc_of (entity_cf (tp));
  out->delete_topic_rc = dds_delete (tp);
  out->second_delete_rc = dds_delete (tp);
  dds_entity_t w2 = dds_create_writer (pub, tp, NULL, NULL);
  out->writer_after_delete = (w2 > 0) ? 1 : w2;
  if (w2 > 0)
    CU_ASSERT_EQUAL_FATAL (dds_delete (w2), DDS_RETCODE_OK);
  /* writer を逆順に全部消す（最後の 1 個で topic の遅延削除が走る） */
  for (int i = nwriters - 1; i >= 0; i--)
    CU_ASSERT_EQUAL_FATAL (dds_delete (wrs[i]), DDS_RETCODE_OK);
  CU_ASSERT_EQUAL (dds_get_children (pub, NULL, 0), 0);
  out->found_after = dds_find_topic (DDS_FIND_SCOPE_PARTICIPANT, pp, "handle_capacity_topic", NULL, 0);
  ddsrt_free (wrs);
  CU_ASSERT_EQUAL (dds_delete (pp), DDS_RETCODE_OK);
}

CU_Test (ddsc_handle_capacity, topic_with_more_than_16384_writers_behaves_like_one, .timeout = 300)
{
  /* 境界: 1 つの publisher・1 つの topic に writer を 17000 個（publisher の子の refc と
     topic の writer の refc が旧上限超）付けても、数は正しく、writer が付いている間の
     topic の削除（遅延）・2 回目の削除・遅延中の writer 作成・writer を全部消したあとの
     topic の有無が、writer 1 個のときと同じ */
  struct topic_case one, many;
  run_topic_case (1, &one);
  run_topic_case (MANY_CHILDREN, &many);
  CU_ASSERT_EQUAL (one.pub_children, 1);
  CU_ASSERT_EQUAL (many.pub_children, MANY_CHILDREN);
  CU_ASSERT_EQUAL (one.topic_refc_with_writers - one.topic_refc_alone, 1u);
  CU_ASSERT_EQUAL (many.topic_refc_with_writers - many.topic_refc_alone, (uint64_t) MANY_CHILDREN);
  CU_ASSERT_EQUAL (many.delete_topic_rc, one.delete_topic_rc);
  CU_ASSERT_EQUAL (many.second_delete_rc, one.second_delete_rc);
  CU_ASSERT_EQUAL (many.writer_after_delete, one.writer_after_delete);
  CU_ASSERT_EQUAL (many.found_after > 0, one.found_after > 0);
  printf ("topic delete with writers: rc=%d/%d, again: %d/%d, writer after: %d/%d, found after: %d/%d\n",
          (int) one.delete_topic_rc, (int) many.delete_topic_rc,
          (int) one.second_delete_rc, (int) many.second_delete_rc,
          (int) one.writer_after_delete, (int) many.writer_after_delete,
          (int) one.found_after, (int) many.found_after);
}

CU_Test (ddsc_handle_capacity, implicit_publisher_disappears_with_last_writer)
{
  /* 正常系: participant に直接作った writer は writer ごとの暗黙の publisher を持ち、
     writer を消すとその publisher も消える（refc 1 ちょうどの drop で親を消す道） */
  dds_entity_t pp = create_quiet_participant ();
  dds_entity_t tp = dds_create_topic (pp, &RoundTripModule_DataType_desc, "handle_capacity_implicit", NULL, NULL);
  CU_ASSERT_FATAL (tp > 0);
  dds_entity_t w1 = dds_create_writer (pp, tp, NULL, NULL);
  dds_entity_t w2 = dds_create_writer (pp, tp, NULL, NULL);
  CU_ASSERT_FATAL (w1 > 0 && w2 > 0);
  dds_entity_t p1 = dds_get_parent (w1), p2 = dds_get_parent (w2);
  CU_ASSERT_FATAL (p1 > 0 && p2 > 0);
  CU_ASSERT_NOT_EQUAL (p1, p2);
  CU_ASSERT_TRUE ((flags_of (entity_cf (p1)) & HDL_FLAG_IMPLICIT) != 0);
  CU_ASSERT_EQUAL (dds_get_children (p1, NULL, 0), 1);
  CU_ASSERT_EQUAL (dds_delete (w1), DDS_RETCODE_OK);
  CU_ASSERT_EQUAL (dds_get_children (p1, NULL, 0), DDS_RETCODE_BAD_PARAMETER);
  CU_ASSERT_EQUAL (dds_get_children (p2, NULL, 0), 1);
  CU_ASSERT_EQUAL (dds_delete (pp), DDS_RETCODE_OK);
}
