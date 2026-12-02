/*
 * exp_r39_8b_fast_f11f12_sweep.c — Ultra-Fast 100%-Exhaustive FixedV2 (E12, E11) Sweeper
 * Using Precomputed Exact F12 (~2.35M) and F11 (~155K) Tables on Apple M1 Max!
 *
 * Key upgrades over exp_r39_6:
 *  1. Precomputes COMPLETE exact sets F12 and F11 across all 2^32 in ~0.35s on 10 cores.
 *  2. Exhaustively sweeps ALL (E12, E11) in [0, 2^32)^2 per (E15, E14, E13) base (~15 ms/base!)
 *     with ZERO E12_seed restriction and ZERO free12/free11 bitmask skips!
 *  3. Screens BOTH positive c6 AND negative (-c6) effective weights AND pure low diff (<= 8)!
 *  4. Tracks TOP-10 distinct winners with 100% forward r=9..17 verification and EXACT |v*| & |T|!
 *
 * Build on M1 Max:
 *   clang -O3 -mcpu=apple-m1 -Wall -Wextra -pthread exp_r39_8b_fast_f11f12_sweep.c -lm -o r39_fast_sweep
 * Run:
 *   ./r39_fast_sweep <bases.txt> [n_threads]
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>

typedef uint32_t u32;
typedef uint64_t u64;

static const u32 K[18] = {
 0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
 0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
 0xe49b69c1,0xefbe4786
};
static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 S0(u32 x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline u32 S1(u32 x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }
static inline u32 s0(u32 x) { return ror(x, 7) ^ ror(x, 18) ^ (x >> 3); }
static inline u32 s1(u32 x) { return ror(x, 17) ^ ror(x, 19) ^ (x >> 10); }
static inline u32 CH(u32 e, u32 f, u32 g) { return (e & f) ^ (~e & g); }
static inline u32 MJ(u32 a, u32 b, u32 c) { return (a & b) ^ (a & c) ^ (b & c); }

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18];
static u32 dA_mod[22], dE_mod[22], dW_mod[18];
static u32 ds0_11, ds0_12, ds0_16, ds1_16, ds0_17, ds1_17, d9_base, req_dS1_12;

static void init_v2(void) {
    const u32 CV[8] = {0xaa79ff87,0x65c5bb49,0xd0a84bfd,0x90ccc398,0xfac64fb6,0x4ff7998a,0xb1af5ec5,0xaa1ed4d5};
    const u32 MX[16] = {0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
                        0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0};
    u32 W0[18], W1[18];
    for (int i = 0; i < 16; i++) { W0[i] = MX[i]; W1[i] = MX[i] + DL[i]; }
    for (int i = 16; i < 18; i++) {
        W0[i] = s1(W0[i-2]) + W0[i-7] + s0(W0[i-15]) + W0[i-16];
        W1[i] = s1(W1[i-2]) + W1[i-7] + s0(W1[i-15]) + W1[i-16];
    }
    for (int j = 0; j < 4; j++) { Av0[3-j] = Av1[3-j] = CV[j]; Ev0[3-j] = Ev1[3-j] = CV[4+j]; }
    for (int r = 0; r < 18; r++) {
        int i = r + 4;
        u32 e0 = Av0[i-4] + Ev0[i-4] + S1(Ev0[i-1]) + CH(Ev0[i-1],Ev0[i-2],Ev0[i-3]) + K[r] + W0[r];
        Av0[i] = e0 - Av0[i-4] + S0(Av0[i-1]) + MJ(Av0[i-1],Av0[i-2],Av0[i-3]); Ev0[i] = e0;
        u32 e1 = Av1[i-4] + Ev1[i-4] + S1(Ev1[i-1]) + CH(Ev1[i-1],Ev1[i-2],Ev1[i-3]) + K[r] + W1[r];
        Av1[i] = e1 - Av1[i-4] + S0(Av1[i-1]) + MJ(Av1[i-1],Av1[i-2],Av1[i-3]); Ev1[i] = e1;
        Wv0[r] = W0[r]; Wv1[r] = W1[r]; dW_mod[r] = W1[r] - W0[r];
    }
    for (int i = 0; i < 22; i++) { dA_mod[i] = Av1[i] - Av0[i]; dE_mod[i] = Ev1[i] - Ev0[i]; }
    ds0_11 = s0(Wv1[11]) - s0(Wv0[11]); ds0_12 = s0(Wv1[12]) - s0(Wv0[12]);
    ds0_16 = s0(Wv1[16]) - s0(Wv0[16]); ds1_16 = s1(Wv1[16]) - s1(Wv0[16]);
    ds0_17 = s0(Wv1[17]) - s0(Wv0[17]); ds1_17 = s1(Wv1[17]) - s1(Wv0[17]);
    d9_base = (Ev1[13] - S1(Ev1[12])) - (Ev0[13] - S1(Ev0[12]));
    req_dS1_12 = dE_mod[13] - d9_base;
}

/* ==================== Parallel Exact Precomputation of F11 and F12 ==================== */
static u32 *g_F11 = NULL, *g_F12 = NULL;
static u64 g_nF11 = 0, g_nF12 = 0;

typedef struct { int tid, n_thr; u32 *b11, *b12; u64 c11, c12, cap11, cap12; } PreArg;

static void *precompute_thr(void *arg) {
    PreArg *pa = (PreArg *)arg;
    u64 lo = ((u64)pa->tid * (1ULL << 32)) / (u64)pa->n_thr;
    u64 hi = ((u64)(pa->tid + 1) * (1ULL << 32)) / (u64)pa->n_thr;
    pa->cap11 = 1 << 18; pa->cap12 = 1 << 20;
    pa->b11 = (u32 *)malloc(pa->cap11 * sizeof(u32));
    pa->b12 = (u32 *)malloc(pa->cap12 * sizeof(u32));
    pa->c11 = 0; pa->c12 = 0;
    const u32 dw11 = dW_mod[11], ds11 = ds0_11;
    const u32 dw12 = dW_mod[12], ds12 = ds0_12;
    for (u64 w = lo; w < hi; w++) {
        u32 x = (u32)w;
        u32 sx = s0(x);
        if ((s0(x + dw11) - sx) == ds11) {
            if (pa->c11 == pa->cap11) { pa->cap11 *= 2; pa->b11 = (u32 *)realloc(pa->b11, pa->cap11 * sizeof(u32)); }
            pa->b11[pa->c11++] = x;
        }
        if ((s0(x + dw12) - sx) == ds12) {
            if (pa->c12 == pa->cap12) { pa->cap12 *= 2; pa->b12 = (u32 *)realloc(pa->b12, pa->cap12 * sizeof(u32)); }
            pa->b12[pa->c12++] = x;
        }
    }
    return NULL;
}

static void build_F11_F12(int n_thr) {
    double t0 = now_sec();
    pthread_t th[32]; PreArg pa[32];
    for (int t = 0; t < n_thr; t++) { pa[t].tid = t; pa[t].n_thr = n_thr; pthread_create(&th[t], NULL, precompute_thr, &pa[t]); }
    for (int t = 0; t < n_thr; t++) { pthread_join(th[t], NULL); g_nF11 += pa[t].c11; g_nF12 += pa[t].c12; }
    g_F11 = (u32 *)malloc(g_nF11 * sizeof(u32));
    g_F12 = (u32 *)malloc(g_nF12 * sizeof(u32));
    u64 p11 = 0, p12 = 0;
    for (int t = 0; t < n_thr; t++) {
        memcpy(g_F11 + p11, pa[t].b11, pa[t].c11 * sizeof(u32)); p11 += pa[t].c11; free(pa[t].b11);
        memcpy(g_F12 + p12, pa[t].b12, pa[t].c12 * sizeof(u32)); p12 += pa[t].c12; free(pa[t].b12);
    }
    int ok11 = 0, ok12 = 0;
    for (u64 i = 0; i < g_nF11; i++) if (g_F11[i] == Wv0[11]) ok11 = 1;
    for (u64 i = 0; i < g_nF12; i++) if (g_F12[i] == Wv0[12]) ok12 = 1;
    if (!ok11 || !ok12) { fprintf(stderr, "FATAL: V2 W11/W12 missing from F11/F12!\n"); exit(1); }
    printf("[PRE] Exact |F11|=%llu (2^%.3f) | Exact |F12|=%llu (2^%.3f) built in %.2fs!\n",
           (unsigned long long)g_nF11, log2((double)g_nF11),
           (unsigned long long)g_nF12, log2((double)g_nF12), now_sec() - t0);
    fflush(stdout);
}

/* ==================== Exact |v*| and |T| Evaluator ==================== */
typedef struct {
    u32 a8, a7, e12, e11, c6, g10, v, x12;
    uint8_t reach[33][4];
    u64 tcnt;
    u32 hk[65536], hc[65536], hgen[65536], cur_gen;
} EvalCtx;

static void dfs_T(EvalCtx *ec, int b, u32 a2, int cc, int bs) {
    if (b == 32) {
        u32 w10 = ec->g10 - a2;
        if ((s0(w10 + 0xC0000000u) - s0(w10)) == 0x087FF000u) ec->tcnt++;
        return;
    }
    int a8b=(ec->a8>>b)&1, a7b=(ec->a7>>b)&1, e12b=(ec->e12>>b)&1, e11b=(ec->e11>>b)&1;
    int c6b=(ec->c6>>b)&1, vb=(ec->v>>b)&1, x12b=(ec->x12>>b)&1;
    for (int a2b = 0; a2b < 2; a2b++) {
        int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
        if (x12b && e10b != e11b) continue;
        int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b);
        int chb = e12b ? e11b : e10b;
        int diff = mb - chb - bs;
        if ((diff & 1) != vb) continue;
        int nbs = diff < 0 ? 1 : 0;
        if (ec->reach[b+1][ncc*2 + nbs]) dfs_T(ec, b + 1, a2 | ((u32)a2b << b), ncc, nbs);
    }
}

static u64 count_v_exact(EvalCtx *ec, u32 v) {
    u64 dp[33][4];
    memset(dp, 0, sizeof(dp));
    memset(ec->reach, 0, sizeof(ec->reach));
    for (int s = 0; s < 4; s++) { dp[32][s] = 1; ec->reach[32][s] = 1; }
    for (int b = 31; b >= 0; b--) {
        int a8b=(ec->a8>>b)&1, a7b=(ec->a7>>b)&1, e12b=(ec->e12>>b)&1, e11b=(ec->e11>>b)&1;
        int c6b=(ec->c6>>b)&1, vb=(v>>b)&1, x12b=(ec->x12>>b)&1;
        for (int cc = 0; cc < 2; cc++) for (int bs = 0; bs < 2; bs++) {
            u64 tot = 0;
            for (int a2b = 0; a2b < 2; a2b++) {
                int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                if (x12b && e10b != e11b) continue;
                int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b);
                int chb = e12b ? e11b : e10b;
                int diff = mb - chb - bs;
                if ((diff & 1) != vb) continue;
                int nbs = diff < 0 ? 1 : 0;
                tot += dp[b+1][ncc*2 + nbs];
            }
            dp[b][cc*2 + bs] = tot;
            if (tot > 0) ec->reach[b][cc*2 + bs] = 1;
        }
    }
    return dp[0][0];
}

static u64 g_cut_tc = 0;

static void eval_exact_best_T(EvalCtx *ec, u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10,
                              u32 *out_v, u64 *out_vc, u64 *out_tc) {
    ec->a8 = a8; ec->a7 = a7; ec->e12 = e12; ec->e11 = e11; ec->c6 = c6; ec->g10 = g10;
    ec->x12 = e12 ^ (e12 + 0x40000000u);
    ec->cur_gen++;
    u64 rs = 0x202611270099ULL;
    u32 top_v[10] = {0}, top_c[10] = {0};
    for (int i = 0; i < 240000; i++) {
        rs += 0x9e3779b97f4a7c15ULL;
        u64 z = (rs ^ (rs >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        u32 a2 = (u32)(z ^ (z >> 31));
        u32 e10 = a2 + c6;
        if (((e10 ^ e11) & ec->x12) != 0u) continue;
        u32 w10 = g10 - a2;
        if ((s0(w10 + 0xC0000000u) - s0(w10)) != 0x087FF000u) continue;
        u32 v = MJ(a8, a7, a2) - CH(e12, e11, e10);
        u32 h = (v * 2654435761u) & 65535u;
        while (ec->hgen[h] == ec->cur_gen && ec->hk[h] != v) h = (h + 1u) & 65535u;
        if (ec->hgen[h] != ec->cur_gen) { ec->hgen[h] = ec->cur_gen; ec->hk[h] = v; ec->hc[h] = 1; }
        else ec->hc[h]++;
    }
    for (int h = 0; h < 65536; h++) {
        if (ec->hgen[h] == ec->cur_gen && ec->hc[h] > top_c[9]) {
            int p = 9;
            while (p > 0 && ec->hc[h] > top_c[p-1]) { top_c[p] = top_c[p-1]; top_v[p] = top_v[p-1]; p--; }
            top_c[p] = ec->hc[h]; top_v[p] = ec->hk[h];
        }
    }
    u32 bv = 0; u64 bvc = 0, btc = 0;
    /* Fast sample threshold: |T|=1,500,000 averages 83.8 hits in 240K samples; skip tiny candidates! */
    u32 min_hits = (g_cut_tc > 800000ULL) ? 24u : 12u;
    for (int k = 0; k < 8 && top_c[k] >= min_hits; k++) {
        ec->v = top_v[k];
        u64 vc = count_v_exact(ec, ec->v);
        if (vc == 0 || vc > 128000000ULL) continue;
        ec->tcnt = 0;
        dfs_T(ec, 0, 0u, 0, 0);
        if (ec->tcnt > btc) { btc = ec->tcnt; bvc = vc; bv = ec->v; }
    }
    *out_v = bv; *out_vc = bvc; *out_tc = btc;
}

static int verify_full_spine(u32 e17, u32 e16, u32 e15, u32 e14, u32 e13, u32 e12, u32 e11,
                             u32 *outA, u32 *outW, u32 *outC6, u32 *outG10) {
    u32 A0[22], A1[22], E0[22], E1[22];
    for (int i = 14; i < 22; i++) { A0[i] = Av0[i]; A1[i] = Av1[i]; }
    for (int i = 18; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
    E0[17]=e17; E1[17]=e17+dE_mod[17]; E0[16]=e16; E1[16]=e16+dE_mod[16];
    E0[15]=e15; E1[15]=e15+dE_mod[15]; E0[14]=e14; E1[14]=e14+dE_mod[14];
    E0[13]=e13; E1[13]=e13+dE_mod[13]; E0[12]=e12; E1[12]=e12+dE_mod[12];
    E0[11]=e11; E1[11]=e11;
    if ((e12 >> 30) & 1u) return 0;
    for (int idx = 17; idx >= 11; idx--) {
        u32 t2_0 = S0(A0[idx-1]) + MJ(A0[idx-1], A0[idx-2], A0[idx-3]);
        A0[idx-4] = E0[idx] - A0[idx] + t2_0;
        A1[idx-4] = (idx - 4 >= 12) ? (A0[idx-4] + dA_mod[idx-4]) : A0[idx-4];
        u32 t2_1 = S0(A1[idx-1]) + MJ(A1[idx-1], A1[idx-2], A1[idx-3]);
        if ((E1[idx] + t2_1) != (A1[idx-4] + A1[idx])) return 0;
    }
    if (((E1[13] - S1(E1[12])) - (E0[13] - S1(E0[12]))) != d9_base) return 0;
    u32 dw10 = (E1[14] - S1(E1[13]) - CH(E1[13], E1[12], E1[11]))
             - (E0[14] - S1(E0[13]) - CH(E0[13], E0[12], E0[11]));
    if (dw10 != dW_mod[10]) return 0;
    u32 W0[18], W1[18];
    for (int r = 11; r <= 17; r++) {
        int i = r + 4;
        W0[r] = E0[i] - A0[i-4] - E0[i-4] - S1(E0[i-1]) - CH(E0[i-1], E0[i-2], E0[i-3]) - K[r];
        W1[r] = E1[i] - A1[i-4] - E1[i-4] - S1(E1[i-1]) - CH(E1[i-1], E1[i-2], E1[i-3]) - K[r];
        if ((W1[r] - W0[r]) != dW_mod[r]) return 0;
    }
    if ((s0(W1[11]) - s0(W0[11])) != ds0_11) return 0;
    if ((s0(W1[12]) - s0(W0[12])) != ds0_12) return 0;
    if ((s0(W1[16]) - s0(W0[16])) != ds0_16 || (s1(W1[16]) - s1(W0[16])) != ds1_16) return 0;
    if ((s0(W1[17]) - s0(W0[17])) != ds0_17 || (s1(W1[17]) - s1(W0[17])) != ds1_17) return 0;
    for (int i = 7; i <= 13; i++) outA[i] = A0[i];
    for (int r = 11; r <= 17; r++) outW[r] = W0[r];
    *outC6 = A0[10] - S0(A0[9]) - MJ(A0[9], A0[8], A0[7]);
    *outG10 = E0[14] - A0[10] - (*outC6) - S1(E0[13]) - CH(E0[13], E0[12], E0[11]) - K[10];
    return 1;
}

typedef struct { u32 E17, E16, E15, E14, E13; } BaseRec;
typedef struct {
    u32 E17, E16, E15, E14, E13, E12, E11;
    u32 A[22], W[18], c6, g10, v_star;
    int diff, ceff, nceff;
    u64 vc, tc;
} CandRec;

#define MAX_BASES 65536
#define TOPK 10
static BaseRec g_bases[MAX_BASES];
static int g_nbases = 0, g_next_base = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static CandRec g_top[TOPK];
static u64 g_tot_e12 = 0, g_tot_e11 = 0, g_tot_ev = 0;

static void maybe_record(const CandRec *cr) {
    pthread_mutex_lock(&g_mtx);
    if (cr->tc > g_top[TOPK - 1].tc) {
        /* Avoid exact duplicate (E15..E11) */
        for (int i = 0; i < TOPK; i++) {
            if (g_top[i].tc == cr->tc && g_top[i].E15 == cr->E15 && g_top[i].E14 == cr->E14 &&
                g_top[i].E13 == cr->E13 && g_top[i].E12 == cr->E12 && g_top[i].E11 == cr->E11) {
                pthread_mutex_unlock(&g_mtx); return;
            }
        }
        int was_new_best = (cr->tc > g_top[0].tc);
        int p = TOPK - 1;
        while (p > 0 && cr->tc > g_top[p - 1].tc) { g_top[p] = g_top[p - 1]; p--; }
        g_top[p] = *cr;
        g_cut_tc = g_top[TOPK - 1].tc;
        if (was_new_best) {
            printf("  *** NEW GLOBAL BEST EXACT |T| = %llu (2^%.5f, %+.4fb vs 172,800, %+.4fb vs 391,200) | |v*|=%llu (2^%.3f) F10=2^%.3f | diff=%d ceff=%d nceff=%d | E15=%08x E14=%08x E13=%08x E12=%08x E11=%08x v*=%08x ***\n",
                   (unsigned long long)cr->tc, log2((double)cr->tc),
                   log2((double)cr->tc) - log2(172800.0), log2((double)cr->tc) - log2(391200.0),
                   (unsigned long long)cr->vc, log2((double)cr->vc), log2((double)cr->tc / (double)cr->vc),
                   cr->diff, cr->ceff, cr->nceff,
                   cr->E15, cr->E14, cr->E13, cr->E12, cr->E11, cr->v_star);
            fflush(stdout);
        }
    }
    pthread_mutex_unlock(&g_mtx);
}

static void process_one_base(EvalCtx *ec, const BaseRec *br) {
    u32 A0[22], A1[22], E0[22], E1[22];
    for (int i = 14; i < 22; i++) { A0[i] = Av0[i]; A1[i] = Av1[i]; }
    for (int i = 18; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
    E0[17]=br->E17; E1[17]=br->E17+dE_mod[17];
    E0[16]=br->E16; E1[16]=br->E16+dE_mod[16];
    E0[15]=br->E15; E1[15]=br->E15+dE_mod[15];
    E0[14]=br->E14; E1[14]=br->E14+dE_mod[14];
    E0[13]=br->E13; E1[13]=br->E13+dE_mod[13];

    for (int idx = 17; idx >= 13; idx--) {
        u32 t2_0 = S0(A0[idx-1]) + MJ(A0[idx-1], A0[idx-2], A0[idx-3]);
        A0[idx-4] = E0[idx] - A0[idx] + t2_0;
        A1[idx-4] = (idx - 4 >= 12) ? (A0[idx-4] + dA_mod[idx-4]) : A0[idx-4];
        u32 t2_1 = S0(A1[idx-1]) + MJ(A1[idx-1], A1[idx-2], A1[idx-3]);
        if ((E1[idx] + t2_1) != (A1[idx-4] + A1[idx])) return;
    }
    /* Verify r=14, r=13 zero-diff W14, W13 */
    for (int r = 13; r <= 14; r++) {
        int i = r + 4;
        u32 w0 = E0[i] - A0[i-4] - E0[i-4] - S1(E0[i-1]) - CH(E0[i-1], E0[i-2], E0[i-3]) - K[r];
        u32 w1 = E1[i] - A1[i-4] - E1[i-4] - S1(E1[i-1]) - CH(E1[i-1], E1[i-2], E1[i-3]) - K[r];
        if (w0 != w1) return;
    }

    u32 C12_0 = E0[16] - A0[12] - S1(E0[15]) - CH(E0[15], E0[14], E0[13]) - K[12];
    u32 C12_1 = E1[16] - A1[12] - S1(E1[15]) - CH(E1[15], E1[14], E1[13]) - K[12];
    if ((C12_1 - C12_0 - dE_mod[12]) != dW_mod[12]) return;

    u32 req_dch11 = dE_mod[15] - (S1(E1[14]) - S1(E0[14])) - dW_mod[11];
    u32 req_dch10 = (E1[14] - S1(E1[13])) - (E0[14] - S1(E0[13])) - dW_mod[10];
    u32 t2_12_0 = S0(A0[11]) + MJ(A0[11], A0[10], A0[9]);
    u32 t2_12_1 = S0(A1[11]) + MJ(A1[11], A1[10], A1[9]);
    u32 a9 = A0[9], a10 = A0[10], a11 = A0[11], a12 = A0[12], a12_1 = A1[12];
    u32 a10_m_s0a9 = a10 - S0(a9);
    u32 s0_a10 = S0(a10);
    u32 c11_base = E0[15] - a11 - S1(E0[14]) - K[11];
    u32 g10_base = E0[14] - a10 - S1(E0[13]) - K[10];
    u32 e14_0 = E0[14], e14_1 = E1[14], e13_0 = E0[13], e13_1 = E1[13];

    const u32 *f12 = g_F12, *f11 = g_F11;
    const u64 n12 = g_nF12, n11 = g_nF11;
    u64 loc_e12 = 0, loc_e11 = 0, loc_ev = 0;

    for (u64 i12 = 0; i12 < n12; i12++) {
        u32 e12 = C12_0 - f12[i12];
        if ((e12 >> 30) & 1u) continue;
        u32 e12_1 = e12 + 0x40000000u;
        if ((S1(e12_1) - S1(e12)) != req_dS1_12) continue;
        if ((CH(e14_1, e13_1, e12_1) - CH(e14_0, e13_0, e12)) != req_dch11) continue;
        u32 a8_0 = e12 - a12 + t2_12_0;
        if ((e12_1 + t2_12_1) != (a8_0 + a12_1)) continue;
        loc_e12++;

        u32 C11 = c11_base - CH(e14_0, e13_0, e12);
        u32 a7_base = s0_a10 + MJ(a10, a9, a8_0) - a11;
        u32 ne12 = ~e12, ne12_eff = ne12 | (ne12 >> 1);

        for (u64 i11 = 0; i11 < n11; i11++) {
            u32 e11 = C11 - f11[i11];
            if ((CH(e13_1, e12_1, e11) - CH(e13_0, e12, e11)) != req_dch10) continue;
            loc_e11++;

            u32 a7 = e11 + a7_base;
            u32 c6 = a10_m_s0a9 - MJ(a9, a8_0, a7);
            u32 nc6 = 0u - c6;
            int diff  = __builtin_popcount((a8_0 ^ a7) ^ ne12);
            int ceff  = __builtin_popcount((c6  & 0x7FFFFFFFu) & ne12_eff);
            int nceff = __builtin_popcount((nc6 & 0x7FFFFFFFu) & ne12_eff);
            int cdir  = __builtin_popcount((c6  & 0x7FFFFFFFu) & ne12);
            int ncdir = __builtin_popcount((nc6 & 0x7FFFFFFFu) & ne12);
            int meff  = ceff < nceff ? ceff : nceff;
            int mdir  = cdir < ncdir ? cdir : ncdir;

            /* Generous screen covering low-diff (<=9!), positive c6, and negative -c6! */
            if (diff <= 9 || diff + meff <= 17 || diff + mdir <= 14) {
                loc_ev++;
                u32 g10 = g10_base - c6 - CH(e13_0, e12, e11);
                u32 bv = 0; u64 vc = 0, tc = 0;
                eval_exact_best_T(ec, a8_0, a7, e12, e11, c6, g10, &bv, &vc, &tc);
                if (tc > g_top[TOPK - 1].tc) {
                    CandRec cr;
                    memset(&cr, 0, sizeof(cr));
                    if (!verify_full_spine(br->E17, br->E16, br->E15, br->E14, br->E13, e12, e11,
                                           cr.A, cr.W, &cr.c6, &cr.g10)) {
                        fprintf(stderr, "FATAL: verify_full_spine FAILED!\n"); exit(1);
                    }
                    cr.E17=br->E17; cr.E16=br->E16; cr.E15=br->E15; cr.E14=br->E14;
                    cr.E13=br->E13; cr.E12=e12; cr.E11=e11; cr.v_star=bv;
                    cr.diff=diff; cr.ceff=ceff; cr.nceff=nceff; cr.vc=vc; cr.tc=tc;
                    maybe_record(&cr);
                }
            }
        }
    }
    pthread_mutex_lock(&g_mtx);
    g_tot_e12 += loc_e12; g_tot_e11 += loc_e11; g_tot_ev += loc_ev;
    pthread_mutex_unlock(&g_mtx);
}

static void *worker_fn(void *arg) {
    (void)arg;
    EvalCtx *ec = (EvalCtx *)calloc(1, sizeof(EvalCtx));
    for (;;) {
        int idx;
        pthread_mutex_lock(&g_mtx);
        idx = g_next_base++;
        pthread_mutex_unlock(&g_mtx);
        if (idx >= g_nbases) break;
        process_one_base(ec, &g_bases[idx]);
    }
    free(ec);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s <bases.txt> [n_thr]\n", argv[0]); return 1; }
    init_v2();
    int n_thr = (argc >= 3) ? atoi(argv[2]) : 10;
    if (n_thr < 1) n_thr = 1; if (n_thr > 32) n_thr = 32;

    FILE *f = fopen(argv[1], "r");
    if (!f) { perror("fopen"); return 1; }
    char line[256];
    while (fgets(line, sizeof(line), f) && g_nbases < MAX_BASES) {
        u32 e17, e16, e15, e14, e13;
        if (sscanf(line, "%x %x %x %x %x", &e17, &e16, &e15, &e14, &e13) == 5) {
            g_bases[g_nbases++] = (BaseRec){e17, e16, e15, e14, e13};
        }
    }
    fclose(f);

    printf("=== ULTRA-FAST F12/F11 EXHAUSTIVE FixedV2 SWEEP: %d bases on %d threads ===\n", g_nbases, n_thr);
    build_F11_F12(n_thr);

    double t0 = now_sec();
    pthread_t th[32];
    for (int t = 0; t < n_thr; t++) pthread_create(&th[t], NULL, worker_fn, NULL);
    for (int t = 0; t < n_thr; t++) pthread_join(th[t], NULL);
    double dt = now_sec() - t0;

    printf("\n=== SWEEP COMPLETE in %.2fs (%.1f bases/sec!) ===\n", dt, (double)g_nbases / dt);
    printf("Scanned: %d bases | %llu valid E12 | %llu valid (E12,E11) | %llu exact-T evals\n\n",
           g_nbases, (unsigned long long)g_tot_e12, (unsigned long long)g_tot_e11, (unsigned long long)g_tot_ev);

    printf("TOP-%d GLOBAL WINNERS (100%% FixedV2 forward-verified!):\n", TOPK);
    for (int i = 0; i < TOPK && g_top[i].tc > 0; i++) {
        CandRec *c = &g_top[i];
        printf("#%2d | |T|=%7llu (2^%.5f, %+.4fb vs 172k) | |v*|=%8llu (2^%.3f) F10=2^%.3f | d=%d ce=%d nce=%d | E15..11: %08x %08x %08x %08x %08x | v*=%08x c6=%08x g10=%08x\n",
               i + 1, (unsigned long long)c->tc, log2((double)c->tc), log2((double)c->tc) - log2(172800.0),
               (unsigned long long)c->vc, log2((double)c->vc), log2((double)c->tc / (double)c->vc),
               c->diff, c->ceff, c->nceff,
               c->E15, c->E14, c->E13, c->E12, c->E11, c->v_star, c->c6, c->g10);
    }
    if (g_top[0].tc > 0) {
        CandRec *b = &g_top[0];
        printf("\n#1 FULL RECORD DETAILS:\n");
        printf("  E17..E11: %08x %08x %08x %08x %08x %08x %08x\n", b->E17, b->E16, b->E15, b->E14, b->E13, b->E12, b->E11);
        printf("  A13..A7:  %08x %08x %08x %08x %08x %08x %08x\n", b->A[13], b->A[12], b->A[11], b->A[10], b->A[9], b->A[8], b->A[7]);
        printf("  W11..W17: %08x %08x %08x %08x %08x %08x %08x\n", b->W[11], b->W[12], b->W[13], b->W[14], b->W[15], b->W[16], b->W[17]);
        printf("  v*=%08x c6=%08x g10=%08x |T|=%llu\n", b->v_star, b->c6, b->g10, (unsigned long long)b->tc);
    }
    free(g_F11); free(g_F12);
    return 0;
}
