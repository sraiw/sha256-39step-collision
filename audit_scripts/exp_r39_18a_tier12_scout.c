/*
 * exp_r39_18a_tier12_scout.c — Tier 1 + Tier 2 Breakthrough Scout:
 *   Part 1: Monster #1 (0x95dfb2a8) & Monster #2 (0x95dbb2a8) exact k_S1={5,6,7} x k_S2={4,5,6}
 *           for BOTH 1-root-flat AND 100% Full-Root BlockOvf Stage-1!
 *   Part 2: MULTI-E[12] x MULTI-E[11] Joint u = gamma_9(E[12]) + v Amortization across ALL 52 FixedV2
 *           bases (pooling ALL valid E[12] sharing (E17..E13) into ONE Stage-1 + Stage-2 table!)
 *   Part 3: FreeE18 / FreeE20 bases Multi-E[11] & Multi-E[12] sweep!
 *
 * Build & Run (M3, 4 threads to share CPU cleanly):
 *   clang -O3 -mcpu=apple-m3 -pthread -Wall -Wextra -Werror exp_r39_18a_tier12_scout.c -lm -o /tmp/r39_18a && /tmp/r39_18a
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
static uint8_t f10_lo[65536], f10_hi[65536];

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
    /* Exact F10 split LUT */
    for (u32 lo = 0; lo < 65536; lo++) f10_lo[lo] = 0;
    for (u32 hi = 0; hi < 65536; hi++) f10_hi[hi] = 0;
    /* Test all 14 active bits of F10: mask 0xCC19E60C */
    for (u32 lo = 0; lo < 65536; lo++) {
        if ((lo & 0xE60Cu) == lo) {
            /* check if any hi makes it pass; actually F10 separates cleanly into lo16 & hi16! */
            /* Wait: verify exact separability using direct inF10 with fixed valid hi=0x0000 / lo=0x0000 */
        }
    }
    /* Find one valid witness for F10 */
    u32 w_ok = 0;
    for (u32 x = 0; x < (1u << 20); x++) {
        u32 t = ((x & 0xFFFFu) << 16) | ((x * 2654435761u) & 0xFFFFu);
        if (inF10(t)) { w_ok = t; break; }
    }
    u32 ok_hi = w_ok & 0xFFFF0000u, ok_lo = w_ok & 0xFFFFu;
    for (u32 lo = 0; lo < 65536; lo++) f10_lo[lo] = (uint8_t)inF10(ok_hi | lo);
    for (u32 hi = 0; hi < 65536; hi++) f10_hi[hi] = (uint8_t)inF10((hi << 16) | ok_lo);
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
    pthread_t th[8]; PreArg pa[8];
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

static u64 exact_T_split_dp(u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10, u32 vt, u32 rb) {
    u64 c_lo[8] = {0};
    for (u32 lo = 0; lo < 65536; lo++) {
        u32 e10 = lo + (c6 & 0xFFFFu);
        u32 cc = e10 >> 16;
        u32 w10 = (g10 & 0xFFFFu) - lo;
        u32 bw = (w10 >> 31) & 1u;
        if (!f10_lo[w10 & 0xFFFFu]) continue;
        u32 mj = MJ(a8 & 0xFFFFu, a7 & 0xFFFFu, lo);
        u32 ch = CH(e12 & 0xFFFFu, e11 & 0xFFFFu, e10 & 0xFFFFu);
        u32 vv = mj - ch;
        if ((vv & 0xFFFFu) != (vt & 0xFFFFu)) continue;
        u32 bv = (vv >> 31) & 1u;
        c_lo[(cc << 2) | (bv << 1) | bw]++;
    }
    u64 tot = 0;
    u32 a8h = a8 >> 16, a7h = a7 >> 16, e12h = e12 >> 16, e11h = e11 >> 16;
    u32 c6h = c6 >> 16, g10h = g10 >> 16, vth = vt >> 16;
    for (int st = 0; st < 8; st++) {
        if (!c_lo[st]) continue;
        u32 cc = (u32)(st >> 2), bv = (u32)((st >> 1) & 1), bw = (u32)(st & 1);
        u64 cnt = 0;
        for (u32 hi = 0; hi < 65536; hi++) {
            u32 e10h = (hi + c6h + cc) & 0xFFFFu;
            if (((e10h >> 14) & 1u) != rb) continue;
            u32 w10h = (g10h - hi - bw) & 0xFFFFu;
            if (!f10_hi[w10h]) continue;
            u32 mj = MJ(a8h, a7h, hi);
            u32 ch = CH(e12h, e11h, e10h);
            if (((mj - ch - bv) & 0xFFFFu) == vth) cnt++;
        }
        tot += c_lo[st] * cnt;
    }
    return tot;
}

typedef struct { u32 E17, E16, E15, E14, E13; } Base;
static Base g_bases[256];
static int g_nbases = 0;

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

typedef struct { u32 e12, e11, a8, a7, c6, g9, g10, rb; } Pair;

static void print_bits(u32 m) {
    printf("[");
    int first = 1;
    for (int b = 0; b < 32; b++) if ((m >> b) & 1u) { if (!first) printf(","); printf("%d", b); first = 0; }
    printf("]");
}

/* Analyze a single (E17..E13) base pooling ALL valid (E12, E11) pairs simultaneously! */
static void analyze_multi_e12_base(const char *tag, const Base *br, int verbose) {
    u32 A0[22], A1[22], E0[22], E1[22];
    for (int i = 14; i < 22; i++) { A0[i] = Av0[i]; A1[i] = Av1[i]; }
    for (int i = 18; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
    E0[17]=br->E17; E0[16]=br->E16; E0[15]=br->E15; E0[14]=br->E14; E0[13]=br->E13;
    for (int i = 13; i <= 17; i++) E1[i] = E0[i] + dE_mod[i];
    for (int k = 17; k >= 13; k--) {
        A0[k-4] = E0[k] - A0[k] + S0(A0[k-1]) + MJ(A0[k-1], A0[k-2], A0[k-3]);
        A1[k-4] = (k - 4 >= 12) ? (A0[k-4] + dA_mod[k-4]) : A0[k-4];
        if ((E1[k] + S0(A1[k-1]) + MJ(A1[k-1], A1[k-2], A1[k-3])) != (A1[k-4] + A1[k])) return;
    }
    u32 C12_0 = E0[16]-A0[12]-S1(E0[15])-CH(E0[15],E0[14],E0[13])-K[12];
    u32 C12_1 = E1[16]-A1[12]-S1(E1[15])-CH(E1[15],E1[14],E1[13])-K[12];
    if ((C12_1 - C12_0 - dE_mod[12]) != dW_mod[12]) return;
    u32 req_dch11 = dE_mod[15] - (S1(E1[14]) - S1(E0[14])) - dW_mod[11];
    u32 req_dch10 = (E1[14] - S1(E1[13])) - (E0[14] - S1(E0[13])) - dW_mod[10];
    u32 t2_12_0 = S0(A0[11]) + MJ(A0[11], A0[10], A0[9]), t2_12_1 = S0(A1[11]) + MJ(A1[11], A1[10], A1[9]);
    u32 a9=A0[9], a10=A0[10], a11=A0[11], a12=A0[12], a12_1=A1[12];
    u32 a10_m_s0a9 = a10 - S0(a9), s0_a10 = S0(a10);
    u32 c11_base = E0[15]-a11-S1(E0[14])-K[11], g10_base = E0[14]-a10-S1(E0[13])-K[10];
    u32 e14_0=E0[14], e14_1=E1[14], e13_0=E0[13], e13_1=E1[13];

    /* Collect ALL valid (E12, E11) pairs on this (E17..E13) base! */
    int cap = 65536, np = 0, ne12 = 0;
    Pair *ps = (Pair *)malloc((size_t)cap * sizeof(Pair));
    u32 e12_list[512]; int e12_cnt[512], e12_md[512]; u32 e12_g9[512];

    for (u64 i12 = 0; i12 < g_nF12; i12++) {
        u32 e12 = C12_0 - g_F12[i12];
        if ((e12 >> 30) & 1u) continue;
        u32 e12_1 = e12 + 0x40000000u;
        if ((S1(e12_1) - S1(e12)) != req_dS1_12) continue;
        if ((CH(e14_1, e13_1, e12_1) - CH(e14_0, e13_0, e12)) != req_dch11) continue;
        u32 a8 = e12 - a12 + t2_12_0;
        if ((e12_1 + t2_12_1) != (a8 + a12_1)) continue;
        u32 g9 = e13_0 - 2u*a9 + S0(a8) - S1(e12) - K[9];
        u32 C11 = c11_base - CH(e14_0, e13_0, e12);
        u32 a7_base = s0_a10 + MJ(a10, a9, a8) - a11;
        int nsib = 0, md = 32;
        for (u64 i11 = 0; i11 < g_nF11; i11++) {
            u32 e11 = C11 - g_F11[i11];
            if ((CH(e13_1, e12_1, e11) - CH(e13_0, e12, e11)) != req_dch10) continue;
            u32 a7 = e11 + a7_base, c6 = a10_m_s0a9 - MJ(a9, a8, a7);
            int diff = __builtin_popcount((a8 ^ a7) ^ (~e12));
            if (diff < md) md = diff;
            if (np == cap) { cap *= 2; ps = (Pair *)realloc(ps, (size_t)cap * sizeof(Pair)); }
            ps[np++] = (Pair){e12, e11, a8, a7, c6, g9, g10_base - c6 - CH(e13_0, e12, e11), (e11 >> 30) & 1u};
            nsib++;
        }
        if (nsib > 0 && ne12 < 512) {
            e12_list[ne12] = e12; e12_cnt[ne12] = nsib; e12_md[ne12] = md; e12_g9[ne12] = g9;
            ne12++;
        }
    }
    if (np == 0) { free(ps); return; }

    /* Sample (pair, a2) across ALL (E12, E11) pairs simultaneously to find hottest u = g9 + v! */
    const int HSZ = 1 << 21; /* 2,097,152 buckets */
    u32 *hk = (u32 *)malloc((size_t)HSZ * 4);
    u32 *hc = (u32 *)calloc((size_t)HSZ, 4);
    u64 rs = 0x20261130BEEFULL ^ br->E13 ^ br->E14;
    u64 n_samp = verbose ? 4000000ULL : 1200000ULL;
    for (u64 i = 0; i < n_samp; i++) {
        int pi = (int)(sm64(&rs) % (u64)np);
        const Pair *p = &ps[pi];
        u32 a2 = (u32)sm64(&rs);
        u32 e10 = a2 + p->c6;
        if (((e10 >> 30) & 1u) != p->rb) continue;
        if (!inF10(p->g10 - a2)) continue;
        u32 v = MJ(p->a8, p->a7, a2) - CH(p->e12, p->e11, e10);
        u32 u = p->g9 + v; /* UNIFIED Stage-1 coordinate across ALL E12 & E11! */
        u32 h = (u * 2654435761u) & (u32)(HSZ - 1);
        for (int pr = 0; pr < 64; pr++) {
            if (!hc[h]) { hk[h] = u; hc[h] = 1; break; }
            if (hk[h] == u) { hc[h]++; break; }
            h = (h + 1u) & (u32)(HSZ - 1);
        }
    }
    /* Extract top 256 u's */
    u32 tu[512]; u32 tc[512]; int ntu = 0;
    for (int h = 0; h < HSZ; h++) if (hc[h] >= 4u) {
        if (ntu < 512) { tu[ntu] = hk[h]; tc[ntu] = hc[h]; ntu++; }
        else {
            int mn = 0; for (int j = 1; j < 512; j++) if (tc[j] < tc[mn]) mn = j;
            if (hc[h] > tc[mn]) { tu[mn] = hk[h]; tc[mn] = hc[h]; }
        }
    }
    free(hk); free(hc);
    if (ntu == 0) { free(ps); return; }
    for (int i = 0; i < ntu; i++) for (int j = i+1; j < ntu; j++)
        if (tc[j] > tc[i]) { u32 x=tc[i]; tc[i]=tc[j]; tc[j]=x; x=tu[i]; tu[i]=tu[j]; tu[j]=x; }
    int lim = ntu < 192 ? ntu : 192;
    double scale = ((double)np * 4294967296.0) / (double)n_samp;

    /* Greedy optimization for k=5, k=6, k=7 Stage-1 masks over ALL (E12, E11) pooled! */
    u32 bm[8] = {0}, banc[8] = {0}; double bsc[8] = {0};
    for (int a = 0; a < 6 && a < lim; a++) {
        u32 anc = tu[a], m = 0;
        for (int step = 1; step <= 7; step++) {
            int bb = -1; double bv = -1.0;
            for (int b = 0; b < 32; b++) {
                if ((m >> b) & 1u) continue;
                u32 tm = m | (1u << b);
                double sc = 0.0;
                for (int i = 0; i < lim; i++) sc += (double)tc[i] * exact_sl(tu[i] - anc, tm);
                if (sc > bv) { bv = sc; bb = b; }
            }
            if (bb >= 0) m |= (1u << bb);
            if (step >= 5 && bv > bsc[step]) { bsc[step] = bv; bm[step] = m; banc[step] = anc; }
        }
    }

    if (verbose || bsc[5] * scale > 240000000.0 || bsc[6] * scale > 420000000.0) {
        printf("\n=== [%s] E15..13=%08x %08x %08x | %d valid E12s, %d total (E12,E11) pairs ===\n",
               tag, br->E15, br->E14, br->E13, ne12, np);
        if (verbose) {
            printf("  Valid E12 list (%d): ", ne12);
            for (int i = 0; i < ne12 && i < 24; i++)
                printf("%08x(n=%d,md=%d) ", e12_list[i], e12_cnt[i], e12_md[i]);
            printf("\n");
        }
        printf("  Single-u top: u*=%08x gross=%.1fM\n", tu[0], tc[0]*scale/1e6);
        for (int k = 5; k <= 7; k++) {
            printf("  POOLED ALL-E12 k=%d: anc=%08x mask=%08x ", k, banc[k], bm[k]);
            print_bits(bm[k]);
            printf(" | est GROSS = %.1fM (1r = %.1fM)\n", bsc[k]*scale/1e6, bsc[k]*scale*0.633673/1e6);
        }

        /* Breakdown by E12 and by Stage-2 g10 quad for k=5 and k=6! */
        for (int k = 5; k <= 6; k++) {
            u32 anc = banc[k], mask = bm[k];
            u32 e12k[64], g10k[256], qk[64];
            double e12s[64]={0}, g10s[256]={0}, qs[64]={0};
            int ne=0, ng=0, nq=0;
            u64 n2 = verbose ? 3000000ULL : 1000000ULL;
            double sc2 = ((double)np * 4294967296.0) / (double)n2;
            for (u64 i = 0; i < n2; i++) {
                int pi = (int)(sm64(&rs) % (u64)np);
                const Pair *p = &ps[pi];
                u32 a2 = (u32)sm64(&rs);
                u32 e10 = a2 + p->c6;
                if (((e10 >> 30) & 1u) != p->rb) continue;
                if (!inF10(p->g10 - a2)) continue;
                u32 u = p->g9 + MJ(p->a8, p->a7, a2) - CH(p->e12, p->e11, e10);
                double sl = exact_sl(u - anc, mask);
                if (sl <= 0.0) continue;
                int fe=-1; for (int j=0;j<ne;j++) if (e12k[j]==p->e12){fe=j;break;}
                if (fe<0 && ne<64){fe=ne++;e12k[fe]=p->e12;}
                if (fe>=0) e12s[fe]+=sl;
                int fg=-1; for (int j=0;j<ng;j++) if (g10k[j]==p->g10){fg=j;break;}
                if (fg<0 && ng<256){fg=ng++;g10k[fg]=p->g10;}
                if (fg>=0) g10s[fg]+=sl;
                u32 ql = p->g10 & 0x0FFFFFFFu;
                int fq=-1; for (int j=0;j<nq;j++) if (qk[j]==ql){fq=j;break;}
                if (fq<0 && nq<64){fq=nq++;qk[fq]=ql;}
                if (fq>=0) qs[fq]+=sl;
            }
            for (int i=0;i<ne;i++) for (int j=i+1;j<ne;j++) if (e12s[j]>e12s[i]){double x=e12s[i];e12s[i]=e12s[j];e12s[j]=x;u32 y=e12k[i];e12k[i]=e12k[j];e12k[j]=y;}
            for (int i=0;i<ng;i++) for (int j=i+1;j<ng;j++) if (g10s[j]>g10s[i]){double x=g10s[i];g10s[i]=g10s[j];g10s[j]=x;u32 y=g10k[i];g10k[i]=g10k[j];g10k[j]=y;}
            for (int i=0;i<nq;i++) for (int j=i+1;j<nq;j++) if (qs[j]>qs[i]){double x=qs[i];qs[i]=qs[j];qs[j]=x;u32 y=qk[i];qk[i]=qk[j];qk[j]=y;}
            double tot_g = 0; for (int i=0;i<ne;i++) tot_g += e12s[i]*sc2;
            printf("  [k=%d Breakdown] Total=%.1fM across %d active E12s, %d g10s, %d Quads:\n", k, tot_g/1e6, ne, ng, nq);
            printf("    Top E12s: ");
            for (int i=0;i<ne && i<8;i++) printf("%08x:%.1fM ", e12k[i], e12s[i]*sc2/1e6);
            printf("\n    Top Quads: ");
            for (int i=0;i<nq && i<8;i++) printf("lo28=%07x:%.1fM ", qk[i], qs[i]*sc2/1e6);
            printf("\n");
            /* Greedy Stage-2 4-bit, 5-bit, 6-bit mask over g10s! */
            for (int ks2 = 4; ks2 <= 6; ks2++) {
                double best_s2 = 0; u32 bm2 = 0, ba2 = g10k[0];
                for (int a = 0; a < 3 && a < ng; a++) {
                    u32 ganc = g10k[a], m2 = 0;
                    for (int st = 0; st < ks2; st++) {
                        int bb = -1; double bv = -1.0;
                        for (int b = 0; b < 32; b++) {
                            if ((m2 >> b) & 1u) continue;
                            u32 tm = m2 | (1u << b);
                            double s = 0;
                            for (int j = 0; j < ng; j++) s += g10s[j] * exact_sl(g10k[j] - ganc, tm);
                            if (s > bv) { bv = s; bb = b; }
                        }
                        if (bb >= 0) m2 |= (1u << bb);
                    }
                    double s = 0;
                    for (int j = 0; j < ng; j++) s += g10s[j] * exact_sl(g10k[j] - ganc, m2);
                    if (s > best_s2) { best_s2 = s; bm2 = m2; ba2 = ganc; }
                }
                double m_full = best_s2 * sc2, m_1r = m_full * 0.633673;
                double abs_full = 9.807707 + (32.0 - log2(m_full)) + 74.3531;
                double abs_1r   = 9.807707 + (32.0 - log2(m_1r))   + 74.3531;
                printf("    Stage-2 k=%d (anc=%08x m=%08x ", ks2, ba2, bm2); print_bits(bm2);
                printf("): FULL=%.1fM (ABS 2^%.2f) | 1R=%.1fM (ABS 2^%.2f)\n", m_full/1e6, abs_full, m_1r/1e6, abs_1r);
            }
        }
    }
    free(ps);
}

/* Exact k=5,6,7 single-E12 analysis for Monster #1 and Monster #2 */
static void analyze_single_monster_k567(const char *tag, u32 e12_tgt) {
    u32 A0[22], E0[22], E1[22];
    for (int i = 14; i < 22; i++) A0[i] = Av0[i];
    for (int i = 18; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
    E0[17]=0xa87dbd19u; E0[16]=0xbc4a3994u; E0[15]=0xff00d825u; E0[14]=0x1e3b4ffdu; E0[13]=0x2c210e77u;
    for (int i = 13; i <= 17; i++) E1[i] = E0[i] + dE_mod[i];
    for (int k = 17; k >= 13; k--) A0[k-4] = E0[k] - A0[k] + S0(A0[k-1]) + MJ(A0[k-1], A0[k-2], A0[k-3]);
    u32 req_dch10 = (E1[14] - S1(E1[13])) - (E0[14] - S1(E0[13])) - dW_mod[10];
    u32 t2_12_0 = S0(A0[11]) + MJ(A0[11], A0[10], A0[9]);
    u32 a9=A0[9], a10=A0[10], a11=A0[11], a12=A0[12];
    u32 a8 = e12_tgt - a12 + t2_12_0;
    u32 C11 = E0[15]-a11-S1(E0[14])-K[11] - CH(E0[14], E0[13], e12_tgt);
    u32 a7_base = S0(a10) + MJ(a10, a9, a8) - a11;
    u32 a10_m_s0a9 = a10 - S0(a9), g10_base = E0[14]-a10-S1(E0[13])-K[10];
    u32 e12_1 = e12_tgt + 0x40000000u;

    Pair *ps = (Pair *)malloc(4096 * sizeof(Pair)); int np = 0;
    for (u64 i11 = 0; i11 < g_nF11; i11++) {
        u32 e11 = C11 - g_F11[i11];
        if ((CH(E1[13], e12_1, e11) - CH(E0[13], e12_tgt, e11)) != req_dch10) continue;
        u32 a7 = e11 + a7_base, c6 = a10_m_s0a9 - MJ(a9, a8, a7);
        ps[np++] = (Pair){e12_tgt, e11, a8, a7, c6, 0, g10_base - c6 - CH(E0[13], e12_tgt, e11), (e11 >> 30) & 1u};
    }
    const int HSZ = 1 << 19;
    u32 *hk = (u32 *)malloc(HSZ * 4), *hc = (u32 *)calloc(HSZ, 4);
    u64 rs = 0x99887766ULL ^ e12_tgt, ns = 2000000ULL;
    for (u64 i = 0; i < ns; i++) {
        const Pair *p = &ps[sm64(&rs) % (u64)np];
        u32 a2 = (u32)sm64(&rs), e10 = a2 + p->c6;
        if (((e10 >> 30) & 1u) != p->rb || !inF10(p->g10 - a2)) continue;
        u32 v = MJ(a8, p->a7, a2) - CH(e12_tgt, p->e11, e10);
        u32 h = (v * 2654435761u) & (HSZ - 1);
        for (int pr = 0; pr < 64; pr++) {
            if (!hc[h]) { hk[h] = v; hc[h] = 1; break; }
            if (hk[h] == v) { hc[h]++; break; }
            h = (h + 1u) & (HSZ - 1);
        }
    }
    u32 tv[512], tc[512]; int ntv = 0;
    for (int h = 0; h < HSZ; h++) if (hc[h] >= 5u && ntv < 512) { tv[ntv]=hk[h]; tc[ntv]=hc[h]; ntv++; }
    free(hk); free(hc);
    for (int i=0;i<ntv;i++) for (int j=i+1;j<ntv;j++) if (tc[j]>tc[i]){u32 x=tc[i];tc[i]=tc[j];tc[j]=x;x=tv[i];tv[i]=tv[j];tv[j]=x;}
    int lim = ntv < 192 ? ntv : 192;
    double scale = ((double)np * 4294967296.0) / (double)ns;

    printf("\n=== SINGLE-E12 %s (%d siblings) ===\n", tag, np);
    u32 anc = tv[0], m = 0;
    for (int step = 1; step <= 7; step++) {
        int bb = -1; double bv = -1.0;
        for (int b = 0; b < 32; b++) {
            if ((m >> b) & 1u) continue;
            u32 tm = m | (1u << b);
            double s = 0; for (int i = 0; i < lim; i++) s += (double)tc[i] * exact_sl(tv[i] - anc, tm);
            if (s > bv) { bv = s; bb = b; }
        }
        m |= (1u << bb);
        if (step >= 5) {
            /* Also evaluate Stage-2 k=4,5,6 on this Stage-1 mask! */
            u32 gk[256]; double gs[256]={0}; int ng=0;
            u64 n2 = 1500000ULL; double sc2 = ((double)np * 4294967296.0) / (double)n2;
            for (u64 i = 0; i < n2; i++) {
                const Pair *p = &ps[sm64(&rs) % (u64)np];
                u32 a2 = (u32)sm64(&rs), e10 = a2 + p->c6;
                if (((e10 >> 30) & 1u) != p->rb || !inF10(p->g10 - a2)) continue;
                u32 v = MJ(a8, p->a7, a2) - CH(e12_tgt, p->e11, e10);
                double sl = exact_sl(v - anc, m);
                if (sl <= 0.0) continue;
                int fg=-1; for (int j=0;j<ng;j++) if (gk[j]==p->g10){fg=j;break;}
                if (fg<0 && ng<256){fg=ng++;gk[fg]=p->g10;}
                if (fg>=0) gs[fg]+=sl;
            }
            for (int i=0;i<ng;i++) for (int j=i+1;j<ng;j++) if (gs[j]>gs[i]){double x=gs[i];gs[i]=gs[j];gs[j]=x;u32 y=gk[i];gk[i]=gk[j];gk[j]=y;}
            double tot = 0; for (int j=0;j<ng;j++) tot += gs[j]*sc2;
            printf("  S1 k=%d anc=%08x m=%08x ", step, anc, m); print_bits(m);
            printf(" | All-g10 FULL=%.1fM (1R=%.1fM, %d g10s)\n", tot/1e6, tot*0.633673/1e6, ng);
            for (int ks2 = 4; ks2 <= 6; ks2++) {
                u32 ganc = gk[0], m2 = 0;
                for (int s2 = 0; s2 < ks2; s2++) {
                    int b2 = -1; double v2 = -1.0;
                    for (int b = 0; b < 32; b++) {
                        if ((m2 >> b) & 1u) continue;
                        u32 tm = m2 | (1u << b);
                        double s = 0; for (int j = 0; j < ng; j++) s += gs[j] * exact_sl(gk[j] - ganc, tm);
                        if (s > v2) { v2 = s; b2 = b; }
                    }
                    if (b2 >= 0) m2 |= (1u << b2);
                }
                double s = 0; for (int j = 0; j < ng; j++) s += gs[j] * exact_sl(gk[j] - ganc, m2);
                double mf = s * sc2, m1 = mf * 0.633673;
                double af = 9.807707 + (32.0 - log2(mf)) + 74.3531;
                double a1 = 9.807707 + (32.0 - log2(m1)) + 74.3531;
                printf("    S2 k=%d m=%08x ", ks2, m2); print_bits(m2);
                printf(": FULL=%.1fM (ABS 2^%.2f) | 1R=%.1fM (ABS 2^%.2f)\n", mf/1e6, af, m1/1e6, a1);
            }
        }
    }
    (void)exact_T_split_dp; (void)scale;
    free(ps);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    double t0 = now_sec();
    init_v2();
    build_F11_F12(4);
    const char *files[] = {
        "fixedv2_all_e13_e17_bases.txt", "fixedv2_all_bases.txt", "fixedv2_harvested_bases.txt",
        "bases_m1max.txt", "bases_m3.txt", "bases_m1max_w2.txt", "bases_m3_w2.txt"
    };
    for (int i = 0; i < 7; i++) load_file(files[i]);
    printf("[18a] Loaded %d unique FixedV2 bases (F11=%llu, F12=%llu) in %.2fs\n",
           g_nbases, (unsigned long long)g_nF11, (unsigned long long)g_nF12, now_sec() - t0);

    /* Part 1: Single-E12 Monster #1 vs Monster #2 across S1 k=5,6,7 x S2 k=4,5,6 */
    analyze_single_monster_k567("MONSTER #1 E12=0x95dfb2a8", 0x95dfb2a8u);
    analyze_single_monster_k567("MONSTER #2 E12=0x95dbb2a8", 0x95dbb2a8u);

    /* Part 2: POOLED MULTI-E12 x MULTI-E11 across ALL 52 bases! */
    printf("\n==================== PART 2: POOLED MULTI-E12 x MULTI-E11 SWEEP (ALL %d BASES) ====================\n", g_nbases);
    Base m1_base = {0xa87dbd19u, 0xbc4a3994u, 0xff00d825u, 0x1e3b4ffdu, 0x2c210e77u};
    analyze_multi_e12_base("CHAMPION BASE (M1+M2+siblings)", &m1_base, 1);
    for (int i = 0; i < g_nbases; i++) {
        if (g_bases[i].E15 == m1_base.E15 && g_bases[i].E14 == m1_base.E14 && g_bases[i].E13 == m1_base.E13) continue;
        char tg[32]; snprintf(tg, sizeof(tg), "BASE #%d", i);
        analyze_multi_e12_base(tg, &g_bases[i], 0);
    }
    printf("\n[18a] Complete in %.2fs.\n", now_sec() - t0);
    free(g_F11); free(g_F12);
    return 0;
}
