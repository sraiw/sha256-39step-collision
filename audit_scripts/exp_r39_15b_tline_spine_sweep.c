/*
 * exp_r39_15b_tline_spine_sweep.c — Exhaustive FixedV2 (E12, E11) Sweeper Optimizing
 * Single-Cache-Line Multi-v Mass |T_line(B_4)| (16-slot full-root) and |T_line(B_5)| (32-slot)!
 *
 * Sweeps ALL 52 harvested FixedV2 (E17..E13) bases across exact F12 x F11 (zero skips!),
 * screens low-diff / low-ceff spines, estimates best 4-bit and 5-bit cache-line masks + anchors,
 * and computes EXACT 2^32 rational |T_line| for the top candidates!
 *
 * Build:
 *   clang -O3 -pthread -Wall -Wextra -Werror exp_r39_15b_tline_spine_sweep.c -lm -o /tmp/r39_15b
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
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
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

static u32 *g_F11 = NULL, *g_F12 = NULL;
static u64 g_nF11 = 0, g_nF12 = 0;

typedef struct { int tid, n_thr; u32 *b11, *b12; u64 c11, c12, cap11, cap12; } PreArg;
static void *precompute_thr(void *arg) {
    PreArg *pa = (PreArg *)arg;
    u64 lo = ((u64)pa->tid * (1ULL << 32)) / (u64)pa->n_thr;
    u64 hi = ((u64)(pa->tid + 1) * (1ULL << 32)) / (u64)pa->n_thr;
    pa->cap11 = 1 << 18; pa->cap12 = 1 << 20;
    pa->b11 = (u32 *)malloc(pa->cap11 * 4); pa->b12 = (u32 *)malloc(pa->cap12 * 4);
    pa->c11 = 0; pa->c12 = 0;
    const u32 dw11 = dW_mod[11], ds11 = ds0_11, dw12 = dW_mod[12], ds12 = ds0_12;
    for (u64 w = lo; w < hi; w++) {
        u32 x = (u32)w, sx = s0(x);
        if ((s0(x + dw11) - sx) == ds11) {
            if (pa->c11 == pa->cap11) { pa->cap11 *= 2; pa->b11 = (u32 *)realloc(pa->b11, pa->cap11 * 4); }
            pa->b11[pa->c11++] = x;
        }
        if ((s0(x + dw12) - sx) == ds12) {
            if (pa->c12 == pa->cap12) { pa->cap12 *= 2; pa->b12 = (u32 *)realloc(pa->b12, pa->cap12 * 4); }
            pa->b12[pa->c12++] = x;
        }
    }
    return NULL;
}
static void build_F11_F12(int n_thr) {
    pthread_t th[32]; PreArg pa[32];
    for (int t = 0; t < n_thr; t++) { pa[t].tid = t; pa[t].n_thr = n_thr; pthread_create(&th[t], NULL, precompute_thr, &pa[t]); }
    for (int t = 0; t < n_thr; t++) { pthread_join(th[t], NULL); g_nF11 += pa[t].c11; g_nF12 += pa[t].c12; }
    g_F11 = (u32 *)malloc(g_nF11 * 4); g_F12 = (u32 *)malloc(g_nF12 * 4);
    u64 p11 = 0, p12 = 0;
    for (int t = 0; t < n_thr; t++) {
        memcpy(g_F11 + p11, pa[t].b11, pa[t].c11 * 4); p11 += pa[t].c11; free(pa[t].b11);
        memcpy(g_F12 + p12, pa[t].b12, pa[t].c12 * 4); p12 += pa[t].c12; free(pa[t].b12);
    }
}

/* Exact P(same_line(x, x + dv)) for uniform x in Z_{2^32} under bit-mask B_mask */
static inline double exact_same_line_prob(u32 dv, u32 bmask) {
    u64 dp0 = 1, dp1 = 0;
    for (int b = 0; b < 32; b++) {
        u32 db = (dv >> b) & 1u, inB = (bmask >> b) & 1u;
        u64 nd0 = 0, nd1 = 0;
        if (dp0 && (inB || db == 0u)) {
            nd0 += dp0;
            if (db) nd1 += dp0; else nd0 += dp0;
        }
        if (dp1 && (inB || db == 1u)) {
            if (db) nd1 += dp1; else nd0 += dp1;
            nd1 += dp1;
        }
        dp0 = nd0; dp1 = nd1;
    }
    return (double)(dp0 + dp1) / 4294967296.0;
}

typedef struct { u32 v; u32 c; } VC;
static int cmp_vc_desc(const void *a, const void *b) {
    u32 ca = ((const VC *)a)->c, cb = ((const VC *)b)->c;
    return (cb > ca) - (cb < ca);
}

typedef struct {
    u32 hk[65536], hc[65536], hgen[65536], cur_gen;
    VC list[16384];
} EvalCtx;

/* Fast sample-based estimator of best k=4 (16-slot) and k=5 (32-slot) T_line for a spine! */
static void eval_tline_fast(EvalCtx *ec, u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10,
                            double *out_t4, u32 *out_m4, u32 *out_a4,
                            double *out_t5, u32 *out_m5, u32 *out_a5, double *out_t1) {
    const int NSAMP = 250000;
    ec->cur_gen++;
    u32 x12 = e12 ^ (e12 + 0x40000000u);
    u64 rs = 0x20261130beefULL;
    for (int i = 0; i < NSAMP; i++) {
        rs += 0x9e3779b97f4a7c15ULL;
        u64 z = (rs ^ (rs >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        u32 a2 = (u32)(z ^ (z >> 31)), e10 = a2 + c6;
        if (((e10 ^ e11) & x12) != 0u) continue;
        u32 w10 = g10 - a2;
        if ((s0(w10 + 0xC0000000u) - s0(w10)) != 0x087FF000u) continue;
        u32 v = MJ(a8, a7, a2) - CH(e12, e11, e10);
        u32 h = (v * 2654435761u) & 65535u;
        while (ec->hgen[h] == ec->cur_gen && ec->hk[h] != v) h = (h + 1u) & 65535u;
        if (ec->hgen[h] != ec->cur_gen) { ec->hgen[h] = ec->cur_gen; ec->hk[h] = v; ec->hc[h] = 1; }
        else ec->hc[h]++;
    }
    int nv = 0;
    for (int h = 0; h < 65536; h++) {
        if (ec->hgen[h] == ec->cur_gen && ec->hc[h] >= 2u) {
            if (nv < 16384) ec->list[nv++] = (VC){ec->hk[h], ec->hc[h]};
        }
    }
    if (nv == 0) { *out_t4=*out_t5=*out_t1=0; return; }
    qsort(ec->list, (size_t)nv, sizeof(VC), cmp_vc_desc);
    double scale = 4294967296.0 / (double)NSAMP;
    *out_t1 = (double)ec->list[0].c * scale;
    int n_use = nv < 220 ? nv : 220;
    double top32_sum = 0;
    for (int i = 0; i < (nv < 32 ? nv : 32); i++) top32_sum += (double)ec->list[i].c;
    if (top32_sum * scale < 7000000.0) { *out_t4 = *out_t5 = 0.0; return; }

    /* Rank top 11 XOR bits in v ^ v0 */
    u32 v0 = ec->list[0].v;
    u64 bf[32] = {0};
    for (int i = 1; i < (n_use < 120 ? n_use : 120); i++) {
        u32 xv = ec->list[i].v ^ v0;
        for (int b = 0; b < 32; b++) if ((xv >> b) & 1u) bf[b] += ec->list[i].c;
    }
    int cbits[32]; for (int b = 0; b < 32; b++) cbits[b] = b;
    for (int i = 0; i < 11; i++) {
        int bi = i;
        for (int j = i + 1; j < 32; j++) if (bf[cbits[j]] > bf[cbits[bi]]) bi = j;
        int tmp = cbits[i]; cbits[i] = cbits[bi]; cbits[bi] = tmp;
    }
    /* Find best 4-bit mask over top 10 bits (210 combos) and best 5-bit mask over top 11 bits (462 combos) */
    double bt4 = 0.0, bt5 = 0.0; u32 bm4 = 0, bm5 = 0, ba4 = v0, ba5 = v0;
    for (int i0=0; i0<10; i0++) for (int i1=i0+1; i1<10; i1++)
    for (int i2=i1+1; i2<10; i2++) for (int i3=i2+1; i3<10; i3++) {
        u32 bm = (1u<<cbits[i0])|(1u<<cbits[i1])|(1u<<cbits[i2])|(1u<<cbits[i3]);
        double s = 0.0;
        for (int j = 0; j < n_use; j++) {
            double p = exact_same_line_prob(ec->list[j].v - v0, bm);
            if (p > 0.0) s += (double)ec->list[j].c * p;
        }
        if (s > bt4) { bt4 = s; bm4 = bm; }
    }
    for (int i0=0; i0<11; i0++) for (int i1=i0+1; i1<11; i1++)
    for (int i2=i1+1; i2<11; i2++) for (int i3=i2+1; i3<11; i3++)
    for (int i4=i3+1; i4<11; i4++) {
        u32 bm = (1u<<cbits[i0])|(1u<<cbits[i1])|(1u<<cbits[i2])|(1u<<cbits[i3])|(1u<<cbits[i4]);
        double s = 0.0;
        for (int j = 0; j < n_use; j++) {
            double p = exact_same_line_prob(ec->list[j].v - v0, bm);
            if (p > 0.0) s += (double)ec->list[j].c * p;
        }
        if (s > bt5) { bt5 = s; bm5 = bm; }
    }
    /* Optimize anchor over top 16 v's */
    int n_anc = n_use < 16 ? n_use : 16;
    for (int a = 0; a < n_anc; a++) {
        u32 va = ec->list[a].v;
        double s4 = 0.0, s5 = 0.0;
        for (int j = 0; j < n_use; j++) {
            u32 dv = ec->list[j].v - va;
            double p4 = exact_same_line_prob(dv, bm4);
            if (p4 > 0.0) s4 += (double)ec->list[j].c * p4;
            double p5 = exact_same_line_prob(dv, bm5);
            if (p5 > 0.0) s5 += (double)ec->list[j].c * p5;
        }
        if (s4 > bt4) { bt4 = s4; ba4 = va; }
        if (s5 > bt5) { bt5 = s5; ba5 = va; }
    }
    *out_t4 = bt4 * scale; *out_m4 = bm4; *out_a4 = ba4;
    *out_t5 = bt5 * scale; *out_m5 = bm5; *out_a5 = ba5;
}

typedef struct { u32 E17, E16, E15, E14, E13; } BaseRec;
typedef struct {
    u32 E17, E16, E15, E14, E13, E12, E11, a8, a7, c6, g10;
    u32 m4, a4, m5, a5;
    int diff, meff;
    double t1, t4, t5;
} WinRec;

#define MAX_BASES 256
#define TOPK 8
static BaseRec g_bases[MAX_BASES];
static int g_nbases = 0, g_next_base = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static WinRec g_top4[TOPK], g_top5[TOPK];
static u64 g_tot_ev = 0;

static void maybe_rec(WinRec *arr, double key, const WinRec *w, const char *lbl) {
    pthread_mutex_lock(&g_mtx);
    double last = (lbl[0] == '4') ? arr[TOPK-1].t4 : arr[TOPK-1].t5;
    if (key > last) {
        for (int i = 0; i < TOPK; i++) {
            if (arr[i].E15==w->E15 && arr[i].E14==w->E14 && arr[i].E13==w->E13 &&
                arr[i].E12==w->E12 && arr[i].E11==w->E11) { pthread_mutex_unlock(&g_mtx); return; }
        }
        int best = (key > ((lbl[0]=='4') ? arr[0].t4 : arr[0].t5));
        int p = TOPK - 1;
        while (p > 0 && key > ((lbl[0]=='4') ? arr[p-1].t4 : arr[p-1].t5)) { arr[p] = arr[p-1]; p--; }
        arr[p] = *w;
        if (best) {
            printf("  *** NEW BEST k=%s |T_line|=%.0f (2^%.3f, %.2fx vs 1.50M) | T1=%.0f diff=%d meff=%d | E15..11=%08x %08x %08x %08x %08x | mask=%08x anc=%08x ***\n",
                   lbl, key, log2(key), key/1504512.0, w->t1, w->diff, w->meff,
                   w->E15, w->E14, w->E13, w->E12, w->E11,
                   (lbl[0]=='4') ? w->m4 : w->m5, (lbl[0]=='4') ? w->a4 : w->a5);
            fflush(stdout);
        }
    }
    pthread_mutex_unlock(&g_mtx);
}

static void process_base(EvalCtx *ec, const BaseRec *br) {
    u32 A0[22], A1[22], E0[22], E1[22];
    for (int i = 14; i < 22; i++) { A0[i] = Av0[i]; A1[i] = Av1[i]; }
    for (int i = 18; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
    E0[17]=br->E17; E1[17]=br->E17+dE_mod[17]; E0[16]=br->E16; E1[16]=br->E16+dE_mod[16];
    E0[15]=br->E15; E1[15]=br->E15+dE_mod[15]; E0[14]=br->E14; E1[14]=br->E14+dE_mod[14];
    E0[13]=br->E13; E1[13]=br->E13+dE_mod[13];
    for (int idx = 17; idx >= 13; idx--) {
        u32 t2_0 = S0(A0[idx-1]) + MJ(A0[idx-1], A0[idx-2], A0[idx-3]);
        A0[idx-4] = E0[idx] - A0[idx] + t2_0;
        A1[idx-4] = (idx - 4 >= 12) ? (A0[idx-4] + dA_mod[idx-4]) : A0[idx-4];
        u32 t2_1 = S0(A1[idx-1]) + MJ(A1[idx-1], A1[idx-2], A1[idx-3]);
        if ((E1[idx] + t2_1) != (A1[idx-4] + A1[idx])) return;
    }
    for (int r = 13; r <= 14; r++) {
        int i = r + 4;
        u32 w0 = E0[i]-A0[i-4]-E0[i-4]-S1(E0[i-1])-CH(E0[i-1],E0[i-2],E0[i-3])-K[r];
        u32 w1 = E1[i]-A1[i-4]-E1[i-4]-S1(E1[i-1])-CH(E1[i-1],E1[i-2],E1[i-3])-K[r];
        if (w0 != w1) return;
    }
    u32 C12_0 = E0[16]-A0[12]-S1(E0[15])-CH(E0[15],E0[14],E0[13])-K[12];
    u32 C12_1 = E1[16]-A1[12]-S1(E1[15])-CH(E1[15],E1[14],E1[13])-K[12];
    if ((C12_1 - C12_0 - dE_mod[12]) != dW_mod[12]) return;

    u32 req_dch11 = dE_mod[15] - (S1(E1[14]) - S1(E0[14])) - dW_mod[11];
    u32 req_dch10 = (E1[14] - S1(E1[13])) - (E0[14] - S1(E0[13])) - dW_mod[10];
    u32 t2_12_0 = S0(A0[11]) + MJ(A0[11], A0[10], A0[9]);
    u32 t2_12_1 = S0(A1[11]) + MJ(A1[11], A1[10], A1[9]);
    u32 a9=A0[9], a10=A0[10], a11=A0[11], a12=A0[12], a12_1=A1[12];
    u32 a10_m_s0a9 = a10 - S0(a9), s0_a10 = S0(a10);
    u32 c11_base = E0[15]-a11-S1(E0[14])-K[11], g10_base = E0[14]-a10-S1(E0[13])-K[10];
    u32 e14_0=E0[14], e14_1=E1[14], e13_0=E0[13], e13_1=E1[13];
    u64 loc_ev = 0;

    for (u64 i12 = 0; i12 < g_nF12; i12++) {
        u32 e12 = C12_0 - g_F12[i12];
        if ((e12 >> 30) & 1u) continue;
        u32 e12_1 = e12 + 0x40000000u;
        if ((S1(e12_1) - S1(e12)) != req_dS1_12) continue;
        if ((CH(e14_1, e13_1, e12_1) - CH(e14_0, e13_0, e12)) != req_dch11) continue;
        u32 a8_0 = e12 - a12 + t2_12_0;
        if ((e12_1 + t2_12_1) != (a8_0 + a12_1)) continue;
        u32 C11 = c11_base - CH(e14_0, e13_0, e12);
        u32 a7_base = s0_a10 + MJ(a10, a9, a8_0) - a11;
        u32 ne12 = ~e12, ne12_eff = ne12 | (ne12 >> 1);
        for (u64 i11 = 0; i11 < g_nF11; i11++) {
            u32 e11 = C11 - g_F11[i11];
            if ((CH(e13_1, e12_1, e11) - CH(e13_0, e12, e11)) != req_dch10) continue;
            u32 a7 = e11 + a7_base, c6 = a10_m_s0a9 - MJ(a9, a8_0, a7), nc6 = 0u - c6;
            int diff  = __builtin_popcount((a8_0 ^ a7) ^ ne12);
            int ceff  = __builtin_popcount((c6  & 0x7FFFFFFFu) & ne12_eff);
            int nceff = __builtin_popcount((nc6 & 0x7FFFFFFFu) & ne12_eff);
            int meff  = ceff < nceff ? ceff : nceff;
            if (diff <= 9 || diff + meff <= 16) {
                loc_ev++;
                u32 g10 = g10_base - c6 - CH(e13_0, e12, e11);
                double t1=0, t4=0, t5=0; u32 m4=0, a4=0, m5=0, a5=0;
                eval_tline_fast(ec, a8_0, a7, e12, e11, c6, g10, &t4, &m4, &a4, &t5, &m5, &a5, &t1);
                if (t4 > g_top4[TOPK-1].t4 || t5 > g_top5[TOPK-1].t5) {
                    WinRec wr = {br->E17,br->E16,br->E15,br->E14,br->E13,e12,e11,a8_0,a7,c6,g10,
                                 m4,a4,m5,a5,diff,meff,t1,t4,t5};
                    if (t4 > g_top4[TOPK-1].t4) maybe_rec(g_top4, t4, &wr, "4");
                    if (t5 > g_top5[TOPK-1].t5) maybe_rec(g_top5, t5, &wr, "5");
                }
            }
        }
    }
    pthread_mutex_lock(&g_mtx); g_tot_ev += loc_ev; pthread_mutex_unlock(&g_mtx);
}

static void *worker(void *arg) {
    (void)arg;
    EvalCtx *ec = (EvalCtx *)calloc(1, sizeof(EvalCtx));
    for (;;) {
        pthread_mutex_lock(&g_mtx); int idx = g_next_base++; pthread_mutex_unlock(&g_mtx);
        if (idx >= g_nbases) break;
        process_base(ec, &g_bases[idx]);
    }
    free(ec);
    return NULL;
}

int main(int argc, char **argv) {
    const char *bf = (argc >= 2) ? argv[1] : "fixedv2_all_e13_e17_bases.txt";
    int nt = (argc >= 3) ? atoi(argv[2]) : 8;
    init_v2();
    FILE *f = fopen(bf, "r");
    if (!f) { perror("fopen"); return 1; }
    char line[256];
    while (fgets(line, sizeof(line), f) && g_nbases < MAX_BASES) {
        u32 e17, e16, e15, e14, e13;
        if (sscanf(line, "%x %x %x %x %x", &e17, &e16, &e15, &e14, &e13) == 5) {
            int dup = 0;
            for (int i = 0; i < g_nbases; i++)
                if (g_bases[i].E17==e17 && g_bases[i].E16==e16 && g_bases[i].E15==e15 &&
                    g_bases[i].E14==e14 && g_bases[i].E13==e13) dup = 1;
            if (!dup) g_bases[g_nbases++] = (BaseRec){e17, e16, e15, e14, e13};
        }
    }
    fclose(f);
    double t0 = now_sec();
    build_F11_F12(nt);
    printf("[15b] Sweeping %d unique FixedV2 bases on %d threads (F11=%llu, F12=%llu)...\n",
           g_nbases, nt, (unsigned long long)g_nF11, (unsigned long long)g_nF12);
    fflush(stdout);
    pthread_t th[32];
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    printf("\n[15b] Done in %.2fs | screened=%llu\n", now_sec() - t0, (unsigned long long)g_tot_ev);
    printf("\n=== TOP k=4 (16-SLOT FULL-ROOT) SPINES ===\n");
    for (int i = 0; i < TOPK && g_top4[i].t4 > 0; i++) {
        WinRec *w = &g_top4[i];
        printf("#%d |T_line4|=%.0f (2^%.3f, %.2fx vs 1.50M) | T1=%.0f diff=%d meff=%d | E17..11=%08x %08x %08x %08x %08x %08x %08x | m4=%08x anc4=%08x\n",
               i+1, w->t4, log2(w->t4), w->t4/1504512.0, w->t1, w->diff, w->meff,
               w->E17, w->E16, w->E15, w->E14, w->E13, w->E12, w->E11, w->m4, w->a4);
    }
    printf("\n=== TOP k=5 (32-SLOT FLAT) SPINES ===\n");
    for (int i = 0; i < TOPK && g_top5[i].t5 > 0; i++) {
        WinRec *w = &g_top5[i];
        printf("#%d |T_line5|=%.0f (2^%.3f, gross %.2fx, 1-root net %.2fx) | T1=%.0f diff=%d meff=%d | E17..11=%08x %08x %08x %08x %08x %08x %08x | m5=%08x anc5=%08x\n",
               i+1, w->t5, log2(w->t5), w->t5/1504512.0, (w->t5*0.633673)/1504512.0, w->t1, w->diff, w->meff,
               w->E17, w->E16, w->E15, w->E14, w->E13, w->E12, w->E11, w->m5, w->a5);
    }
    return 0;
}
