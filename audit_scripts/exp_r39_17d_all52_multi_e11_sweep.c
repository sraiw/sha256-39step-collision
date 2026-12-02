/*
 * exp_r39_17d_all52_multi_e11_sweep.c — Exhaustive 52-Base FixedV2 Multi-E11 Sweep!
 *
 * Sweeps ALL unique harvested FixedV2 (E17..E13) bases x ALL valid E12 values, and for every
 * (base, E12) with valid E11 siblings (typically 128..1024 siblings!), evaluates the
 * COMBINED Multi-E11 Top-Nibble Quad & All-E11 mass inside the optimal 5-bit Stage-1 cache line!
 *
 * Checks whether our champion (E17..E12) base (47.28M exact-g10 / 95.15M Quad-1 / 204.48M all-512)
 * is ALSO #1 across ALL 52 bases, or if an even bigger Multi-E11 cluster exists!
 *
 * Build & Run (M3):
 *   clang -O3 -mcpu=apple-m3 -pthread -Wall -Wextra -Werror exp_r39_17d_all52_multi_e11_sweep.c -lm -o /tmp/r39_17d && /tmp/r39_17d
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
 0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
 0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
 0xe49b69c1u,0xefbe4786u
};
static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 S0(u32 x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline u32 S1(u32 x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }
static inline u32 s0(u32 x) { return ror(x, 7) ^ ror(x, 18) ^ (x >> 3); }
static inline u32 s1(u32 x) { return ror(x, 17) ^ ror(x, 19) ^ (x >> 10); }
static inline u32 CH(u32 e, u32 f, u32 g) { return (e & f) ^ (~e & g); }
static inline u32 MJ(u32 a, u32 b, u32 c) { return (a & b) ^ (a & c) ^ (b & c); }
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}
static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18];
static u32 dA_mod[22], dE_mod[22], dW_mod[18];
static u32 ds0_11, ds0_12, d9_base, req_dS1_12;

static void init_v2(void) {
    const u32 CV[8] = {0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u};
    const u32 MX[16] = {0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
                        0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0};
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
    d9_base = (Ev1[13] - S1(Ev1[12])) - (Ev0[13] - S1(Ev0[12]));
    req_dS1_12 = dE_mod[13] - d9_base;
}

static u32 *g_F11 = NULL, *g_F12 = NULL;
static u64 g_nF11 = 0, g_nF12 = 0;
typedef struct { int tid, nt; u32 *b11, *b12; u64 c11, c12, cap11, cap12; } PreArg;
static void *pre_thr(void *arg) {
    PreArg *pa = (PreArg *)arg;
    u64 lo = ((u64)pa->tid * (1ULL << 32)) / (u64)pa->nt, hi = ((u64)(pa->tid + 1) * (1ULL << 32)) / (u64)pa->nt;
    pa->cap11 = 1 << 18; pa->cap12 = 1 << 20;
    pa->b11 = (u32 *)malloc(pa->cap11 * 4); pa->b12 = (u32 *)malloc(pa->cap12 * 4);
    pa->c11 = pa->c12 = 0;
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
static void build_F11_F12(int nt) {
    pthread_t th[16]; PreArg pa[16];
    for (int t = 0; t < nt; t++) { pa[t].tid = t; pa[t].nt = nt; pthread_create(&th[t], NULL, pre_thr, &pa[t]); }
    for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); g_nF11 += pa[t].c11; g_nF12 += pa[t].c12; }
    g_F11 = (u32 *)malloc(g_nF11 * 4); g_F12 = (u32 *)malloc(g_nF12 * 4);
    u64 p11 = 0, p12 = 0;
    for (int t = 0; t < nt; t++) {
        memcpy(g_F11 + p11, pa[t].b11, pa[t].c11 * 4); p11 += pa[t].c11; free(pa[t].b11);
        memcpy(g_F12 + p12, pa[t].b12, pa[t].c12 * 4); p12 += pa[t].c12; free(pa[t].b12);
    }
}

static inline double exact_sl(u32 dv, u32 bmask) {
    u64 dp0 = 1, dp1 = 0;
    for (int b = 0; b < 32; b++) {
        u32 db = (dv >> b) & 1u, inB = (bmask >> b) & 1u;
        u64 nd0 = 0, nd1 = 0;
        if (dp0 && (inB || db == 0u)) { nd0 += dp0; if (db) nd1 += dp0; else nd0 += dp0; }
        if (dp1 && (inB || db == 1u)) { if (db) nd1 += dp1; else nd0 += dp1; nd1 += dp1; }
        dp0 = nd0; dp1 = nd1;
    }
    return (double)(dp0 + dp1) / 4294967296.0;
}

typedef struct { u32 E17, E16, E15, E14, E13; } Base;
static Base g_bases[256];
static int g_nbases = 0;

typedef struct {
    u32 E17, E16, E15, E14, E13, E12;
    int n_sib, min_diff;
    u32 best_m5, best_anc, best_g10_lo;
    double est_g10_exact, est_quad1, est_all_sibs;
} E12Res;

static E12Res g_top[10];
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static int g_next_b = 0;
static u64 g_tot_e12 = 0;

/* Fast multi-E11 cluster estimator for a single (base, E12):
   Samples 8,192 random a2s per sibling (weighted across all valid E11s, grouped by top-nibble quad!) */
static void eval_e12_cluster(const Base *br, u32 a8, u32 e12, const u32 *e11s, const u32 *a7s,
                             const u32 *c6s, const u32 *g10s, int nsib, int min_diff) {
    /* First sample 400K (sib, a2) pairs across ALL siblings to find the hottest v-cluster & best 5-bit Stage-1 mask! */
    u64 rs = 0x20261130AAULL ^ e12 ^ br->E13;
    /* Simple open-addressing hash for v counts across all siblings */
    const int HSZ = 65536;
    u32 *hk = (u32 *)malloc((size_t)HSZ * 4);
    u32 *hc = (u32 *)calloc((size_t)HSZ, 4);
    u64 n_samp = 400000ULL;
    for (u64 i = 0; i < n_samp; i++) {
        int si = (int)(sm64(&rs) % (u64)nsib);
        u32 a2 = (u32)sm64(&rs);
        u32 e10 = a2 + c6s[si];
        if (((e10 >> 30) & 1u) != ((e11s[si] >> 30) & 1u)) continue;
        if (!inF10(g10s[si] - a2)) continue;
        u32 v = MJ(a8, a7s[si], a2) - CH(e12, e11s[si], e10);
        u32 h = (v * 2654435761u) & (u32)(HSZ - 1);
        while (hc[h] && hk[h] != v) h = (h + 1u) & (u32)(HSZ - 1);
        if (!hc[h]) hk[h] = v;
        hc[h]++;
    }
    /* Collect top 128 v's */
    u32 tv[256]; u32 tc[256]; int ntv = 0;
    for (int h = 0; h < HSZ; h++) if (hc[h] >= 3u) {
        if (ntv < 256) { tv[ntv] = hk[h]; tc[ntv] = hc[h]; ntv++; }
    }
    free(hk); free(hc);
    if (ntv == 0) return;
    /* Sort top v's desc */
    for (int i = 0; i < ntv; i++) for (int j = i+1; j < ntv; j++)
        if (tc[j] > tc[i]) { u32 x=tc[i]; tc[i]=tc[j]; tc[j]=x; x=tv[i]; tv[i]=tv[j]; tv[j]=x; }
    int lim = ntv < 64 ? ntv : 64;

    /* Greedy 5-bit Stage-1 mask around top 4 anchors */
    double best_score = 0.0; u32 best_m5 = 0, best_anc = tv[0];
    for (int a = 0; a < 4 && a < lim; a++) {
        u32 anc = tv[a]; u32 m = 0;
        for (int step = 0; step < 5; step++) {
            int bb = -1; double bv = -1.0;
            for (int b = 0; b < 32; b++) {
                if ((m >> b) & 1u) continue;
                u32 tm = m | (1u << b);
                double sc = 0.0;
                for (int i = 0; i < lim; i++) sc += (double)tc[i] * exact_sl(tv[i] - anc, tm);
                if (sc > bv) { bv = sc; bb = b; }
            }
            if (bb >= 0) m |= (1u << bb);
        }
        double sc = 0.0;
        for (int i = 0; i < lim; i++) sc += (double)tc[i] * exact_sl(tv[i] - anc, m);
        if (sc > best_score) { best_score = sc; best_m5 = m; best_anc = anc; }
    }
    double scale = ((double)nsib * 4294967296.0) / (double)n_samp;
    double est_all = best_score * scale;
    if (est_all < 40000000.0) return; /* filter out small clusters quickly */

    /* Now estimate per-quad & per-exact-g10 mass inside (best_anc, best_m5) with 600K fresh samples! */
    u32 g10_keys[64], quad_keys[32]; double g10_sc[64] = {0}, quad_sc[32] = {0};
    int ngk = 0, nqk = 0;
    u64 n2 = 600000ULL;
    for (u64 i = 0; i < n2; i++) {
        int si = (int)(sm64(&rs) % (u64)nsib);
        u32 a2 = (u32)sm64(&rs);
        u32 e10 = a2 + c6s[si];
        if (((e10 >> 30) & 1u) != ((e11s[si] >> 30) & 1u)) continue;
        if (!inF10(g10s[si] - a2)) continue;
        u32 v = MJ(a8, a7s[si], a2) - CH(e12, e11s[si], e10);
        double sl = exact_sl(v - best_anc, best_m5);
        if (sl <= 0.0) continue;
        u32 g10 = g10s[si], ql = g10 & 0x0FFFFFFFu;
        int fi = -1; for (int j = 0; j < ngk; j++) if (g10_keys[j] == g10) { fi = j; break; }
        if (fi < 0 && ngk < 64) { fi = ngk++; g10_keys[fi] = g10; }
        if (fi >= 0) g10_sc[fi] += sl;
        int fq = -1; for (int j = 0; j < nqk; j++) if (quad_keys[j] == ql) { fq = j; break; }
        if (fq < 0 && nqk < 32) { fq = nqk++; quad_keys[fq] = ql; }
        if (fq >= 0) quad_sc[fq] += sl;
    }
    double scale2 = ((double)nsib * 4294967296.0) / (double)n2;
    double best_g10 = 0.0, best_q1 = 0.0, sum_all = 0.0; u32 best_ql = 0;
    for (int j = 0; j < ngk; j++) { double v = g10_sc[j] * scale2; sum_all += v; if (v > best_g10) best_g10 = v; }
    for (int j = 0; j < nqk; j++) { double v = quad_sc[j] * scale2; if (v > best_q1) { best_q1 = v; best_ql = quad_keys[j]; } }

    E12Res r = {br->E17, br->E16, br->E15, br->E14, br->E13, e12, nsib, min_diff, best_m5, best_anc, best_ql,
                best_g10, best_q1, sum_all};
    pthread_mutex_lock(&g_mtx);
    if (r.est_quad1 > g_top[9].est_quad1) {
        int p = 9; while (p > 0 && r.est_quad1 > g_top[p-1].est_quad1) { g_top[p] = g_top[p-1]; p--; }
        g_top[p] = r;
    }
    pthread_mutex_unlock(&g_mtx);
}

static void *worker(void *arg) {
    (void)arg;
    u32 *e11s = (u32 *)malloc(4096 * 4), *a7s = (u32 *)malloc(4096 * 4);
    u32 *c6s  = (u32 *)malloc(4096 * 4), *g10s = (u32 *)malloc(4096 * 4);
    for (;;) {
        pthread_mutex_lock(&g_mtx); int idx = g_next_b++; pthread_mutex_unlock(&g_mtx);
        if (idx >= g_nbases) break;
        const Base *br = &g_bases[idx];
        u32 A0[22], A1[22], E0[22], E1[22];
        for (int i = 14; i < 22; i++) { A0[i] = Av0[i]; A1[i] = Av1[i]; }
        for (int i = 18; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
        E0[17]=br->E17; E0[16]=br->E16; E0[15]=br->E15; E0[14]=br->E14; E0[13]=br->E13;
        for (int i = 13; i <= 17; i++) E1[i] = E0[i] + dE_mod[i];
        int ok = 1;
        for (int k = 17; k >= 13; k--) {
            A0[k-4] = E0[k] - A0[k] + S0(A0[k-1]) + MJ(A0[k-1], A0[k-2], A0[k-3]);
            A1[k-4] = (k - 4 >= 12) ? (A0[k-4] + dA_mod[k-4]) : A0[k-4];
            if ((E1[k] + S0(A1[k-1]) + MJ(A1[k-1], A1[k-2], A1[k-3])) != (A1[k-4] + A1[k])) { ok = 0; break; }
        }
        if (!ok) continue;
        u32 C12_0 = E0[16]-A0[12]-S1(E0[15])-CH(E0[15],E0[14],E0[13])-K[12];
        u32 C12_1 = E1[16]-A1[12]-S1(E1[15])-CH(E1[15],E1[14],E1[13])-K[12];
        if ((C12_1 - C12_0 - dE_mod[12]) != dW_mod[12]) continue;
        u32 req_dch11 = dE_mod[15] - (S1(E1[14]) - S1(E0[14])) - dW_mod[11];
        u32 req_dch10 = (E1[14] - S1(E1[13])) - (E0[14] - S1(E0[13])) - dW_mod[10];
        u32 t2_12_0 = S0(A0[11]) + MJ(A0[11], A0[10], A0[9]), t2_12_1 = S0(A1[11]) + MJ(A1[11], A1[10], A1[9]);
        u32 a9=A0[9], a10=A0[10], a11=A0[11], a12=A0[12], a12_1=A1[12];
        u32 a10_m_s0a9 = a10 - S0(a9), s0_a10 = S0(a10);
        u32 c11_base = E0[15]-a11-S1(E0[14])-K[11], g10_base = E0[14]-a10-S1(E0[13])-K[10];
        u32 e14_0=E0[14], e14_1=E1[14], e13_0=E0[13], e13_1=E1[13];

        for (u64 i12 = 0; i12 < g_nF12; i12++) {
            u32 e12 = C12_0 - g_F12[i12];
            if ((e12 >> 30) & 1u) continue;
            u32 e12_1 = e12 + 0x40000000u;
            if ((S1(e12_1) - S1(e12)) != req_dS1_12) continue;
            if ((CH(e14_1, e13_1, e12_1) - CH(e14_0, e13_0, e12)) != req_dch11) continue;
            u32 a8 = e12 - a12 + t2_12_0;
            if ((e12_1 + t2_12_1) != (a8 + a12_1)) continue;
            u32 C11 = c11_base - CH(e14_0, e13_0, e12);
            u32 a7_base = s0_a10 + MJ(a10, a9, a8) - a11;
            int nsib = 0, min_diff = 32;
            for (u64 i11 = 0; i11 < g_nF11; i11++) {
                u32 e11 = C11 - g_F11[i11];
                if ((CH(e13_1, e12_1, e11) - CH(e13_0, e12, e11)) != req_dch10) continue;
                u32 a7 = e11 + a7_base, c6 = a10_m_s0a9 - MJ(a9, a8, a7);
                int diff = __builtin_popcount((a8 ^ a7) ^ (~e12));
                if (diff < min_diff) min_diff = diff;
                if (nsib < 4096) {
                    e11s[nsib] = e11; a7s[nsib] = a7; c6s[nsib] = c6;
                    g10s[nsib] = g10_base - c6 - CH(e13_0, e12, e11);
                    nsib++;
                }
            }
            if (nsib > 0 && min_diff <= 10) {
                __atomic_fetch_add(&g_tot_e12, 1ULL, __ATOMIC_RELAXED);
                eval_e12_cluster(br, a8, e12, e11s, a7s, c6s, g10s, nsib, min_diff);
            }
        }
    }
    free(e11s); free(a7s); free(c6s); free(g10s);
    return NULL;
}

static void load_file(const char *fn) {
    FILE *f = fopen(fn, "r"); if (!f) return;
    char ln[256];
    while (fgets(ln, sizeof(ln), f) && g_nbases < 256) {
        u32 a,b,c,d,e;
        if (sscanf(ln, "%x %x %x %x %x", &a,&b,&c,&d,&e) == 5) {
            int dup = 0;
            for (int i=0; i<g_nbases; i++)
                if (g_bases[i].E17==a && g_bases[i].E16==b && g_bases[i].E15==c && g_bases[i].E14==d && g_bases[i].E13==e) dup=1;
            if (!dup) g_bases[g_nbases++] = (Base){a,b,c,d,e};
        }
    }
    fclose(f);
}

int main(void) {
    double t0 = now_sec();
    init_v2();
    const char *files[] = {
        "fixedv2_all_e13_e17_bases.txt", "fixedv2_all_bases.txt", "fixedv2_harvested_bases.txt",
        "bases_m1max.txt", "bases_m3.txt", "bases_m1max_w2.txt", "bases_m3_w2.txt"
    };
    for (int i = 0; i < 7; i++) load_file(files[i]);
    build_F11_F12(8);
    printf("[17d] Sweeping %d unique FixedV2 bases across exact F12 x F11 for Multi-E11 Quad-1 clusters...\n", g_nbases);
    pthread_t th[8];
    for (int t = 0; t < 8; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < 8; t++) pthread_join(th[t], NULL);
    printf("[17d] Done in %.2fs | evaluated %llu low-diff (base, E12) clusters!\n\n", now_sec() - t0, (unsigned long long)g_tot_e12);
    printf("=== TOP 10 MULTI-E11 (base, E12) CLUSTERS ACROSS ALL %d FIXED-V2 BASES ===\n", g_nbases);
    for (int i = 0; i < 10 && g_top[i].est_quad1 > 0; i++) {
        E12Res *r = &g_top[i];
        printf("#%2d Quad1=%.1fM | ExactG10=%.1fM | AllE11=%.1fM | nsib=%4d md=%2d | E15..12=%08x %08x %08x %08x | m5=%08x anc=%08x\n",
               i+1, r->est_quad1/1e6, r->est_g10_exact/1e6, r->est_all_sibs/1e6,
               r->n_sib, r->min_diff, r->E15, r->E14, r->E13, r->E12, r->best_m5, r->best_anc);
    }
    free(g_F11); free(g_F12);
    return 0;
}
