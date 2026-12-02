/*
 * exp_r39_21a_multi_e12_copack.c — Exhaustive Multi-(E13, E12, E11) Co-Packing Audit!
 *
 * Key Algebraic Insight:
 *   W[14], W[15], W[16]*, W[17]* depend ONLY on (E[17..14], A[14..21], E[18..21]) — they are
 *   100% INVARIANT to E[13], E[12], AND E[11]!
 *   Furthermore, Stage-1's g_16 and NEON F_9(W_9) depend ONLY on the SINGLE combined word:
 *       Z(E13, E12, E11, a2) = gamma_9(E13, E12) + v(E13, E12, E11, a2)  (mod 2^32)
 *   and Stage-2's g_17 depends ONLY on gamma_10(E13, E12, E11)!
 *   Therefore ANY distinct valid (E13, E12, E11) triples whose (Z, gamma_10) land in the SAME
 *   Stage-1 and Stage-2 cache lines stack with ZERO extra DRAM reads!
 *
 * Build & Run:
 *   clang -O3 -march=native -pthread -Wall -Wextra -Werror \
 *         audit_scripts/exp_r39_21a_multi_e12_copack.c -lm -o /tmp/r39_21a && /tmp/r39_21a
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

/* Exact split-DP for |T(v)| with exact F10 bits = 0xCC19E60C */
static const int F10_LO[7] = {2,3,9,10,13,14,15};
static const int F10_HI[7] = {16,19,20,26,27,30,31};
static uint8_t F10_LUT[128][128];
static void init_f10_lut(void) {
    for (int li = 0; li < 128; li++) {
        u32 wlo = 0;
        for (int j = 0; j < 7; j++) if ((li >> j) & 1) wlo |= (1u << F10_LO[j]);
        for (int hi = 0; hi < 128; hi++) {
            u32 w = wlo;
            for (int j = 0; j < 7; j++) if ((hi >> j) & 1) w |= (1u << F10_HI[j]);
            F10_LUT[li][hi] = (uint8_t)inF10(w);
        }
    }
}

typedef struct {
    u32 e13, e12, e11, a8, a7, c6, g9, g10;
    int diff;
} Triple;

int main(void) {
    double t0 = now_sec();
    init_v2();
    init_f10_lut();
    build_F11_F12(8);

    const char *files[] = {
        "audit_scripts/fixedv2_all_e13_e17_bases.txt", "audit_scripts/fixedv2_all_bases.txt",
        "audit_scripts/fixedv2_harvested_bases.txt", "audit_scripts/bases_m1max.txt",
        "audit_scripts/bases_m3.txt", "audit_scripts/bases_m1max_w2.txt", "audit_scripts/bases_m3_w2.txt"
    };
    for (int i = 0; i < 7; i++) load_file(files[i]);

    /* Monster #1/#2 shared (E17..E14): a87dbd19 bc4a3994 ff00d825 1e3b4ffd */
    const u32 M_E17 = 0xa87dbd19u, M_E16 = 0xbc4a3994u, M_E15 = 0xff00d825u, M_E14 = 0x1e3b4ffdu, M_E13 = 0x2c210e77u;

    /* Find ALL harvested bases sharing (E17..E14) (i.e. identical W[14], W[15], W[16]*, W[17]*!) */
    Base compat[64]; int ncompat = 0;
    compat[ncompat++] = (Base){M_E17, M_E16, M_E15, M_E14, M_E13};
    for (int i = 0; i < g_nbases; i++) {
        if (g_bases[i].E17 == M_E17 && g_bases[i].E16 == M_E16 && g_bases[i].E15 == M_E15 && g_bases[i].E14 == M_E14) {
            if (g_bases[i].E13 != M_E13 && ncompat < 64) compat[ncompat++] = g_bases[i];
        }
    }
    printf("[21a] Found %d bases sharing Monster #1/#2's exact (E17..E14) [identical W14..W17] (loaded %d total bases in %.2fs)\n",
           ncompat, g_nbases, now_sec() - t0);

    /* Monster #1's exact Centroid Stage-1 & Stage-2 targets */
    /* Compute Monster #1's exact g9 */
    u32 A0[22], A1[22], E0[22], E1[22];
    for (int i = 14; i < 22; i++) { A0[i] = Av0[i]; A1[i] = Av1[i]; }
    for (int i = 18; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
    E0[17]=M_E17; E0[16]=M_E16; E0[15]=M_E15; E0[14]=M_E14; E0[13]=M_E13;
    for (int i = 13; i <= 17; i++) E1[i] = E0[i] + dE_mod[i];
    for (int k = 17; k >= 13; k--) {
        A0[k-4] = E0[k] - A0[k] + S0(A0[k-1]) + MJ(A0[k-1], A0[k-2], A0[k-3]);
        A1[k-4] = (k - 4 >= 12) ? (A0[k-4] + dA_mod[k-4]) : A0[k-4];
    }
    u32 t2_12_0 = S0(A0[11]) + MJ(A0[11], A0[10], A0[9]);
    u32 m1_e12 = 0x95dfb2a8u;
    u32 m1_a8 = m1_e12 - A0[12] + t2_12_0;
    u32 m1_g9 = M_E13 - 2u*A0[9] - S1(m1_e12) - K[9] + S0(m1_a8);
    u32 m1_Z_anc5 = m1_g9 + 0x2865f117u;
    u32 m1_Z_anc6 = m1_g9 + 0x286df117u;
    const u32 M1_MASK5 = 0x00780200u; /* [9,19,20,21,22] */
    const u32 M1_MASK6 = 0x00784200u; /* [9,14,19,20,21,22] */
    const u32 M1_MASK7 = 0x007a4200u; /* [9,14,17,19,20,21,22] */
    const u32 Q1_LO = 0x057acc2bu, Q2_LO = 0x057acc33u;
    printf("[21a] Monster #1: E12=%08x A8=%08x g9=%08x | Z_anc5=%08x Z_anc6=%08x | Q1=%07x Q2=%07x\n\n",
           m1_e12, m1_a8, m1_g9, m1_Z_anc5, m1_Z_anc6, Q1_LO, Q2_LO);

    /* Enumerate ALL valid (E13, E12, E11) across all compatible E13 bases! */
    int total_e12_valid = 0;
    int q12_e12_hits = 0;
    double tot_k5_other_full = 0.0, tot_k6_other_full = 0.0, tot_k7_other_full = 0.0;
    double m1_k5_full = 0.0, m1_k6_full = 0.0, m1_k7_full = 0.0;

    printf("=== CHECKING ALL VALID (E13, E12) SIBLINGS FOR FREE CO-PACKING INTO MONSTER #1 (Z_anc, Q1+Q2) ===\n");
    for (int bi = 0; bi < ncompat; bi++) {
        E0[17]=compat[bi].E17; E0[16]=compat[bi].E16; E0[15]=compat[bi].E15; E0[14]=compat[bi].E14; E0[13]=compat[bi].E13;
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
        u32 t2_0 = S0(A0[11]) + MJ(A0[11], A0[10], A0[9]);
        u32 t2_1 = S0(A1[11]) + MJ(A1[11], A1[10], A1[9]);
        u32 a9=A0[9], a10=A0[10], a11=A0[11], a12=A0[12], a12_1=A1[12];
        u32 a10_m_s0a9 = a10 - S0(a9), s0_a10 = S0(a10);
        u32 c11_base = E0[15]-a11-S1(E0[14])-K[11], g10_base = E0[14]-a10-S1(E0[13])-K[10];
        u32 e14_0=E0[14], e14_1=E1[14], e13_0=E0[13], e13_1=E1[13];

        u32 *e11s = (u32 *)malloc(8192 * 4), *a7s = (u32 *)malloc(8192 * 4);
        u32 *c6s  = (u32 *)malloc(8192 * 4), *g10s = (u32 *)malloc(8192 * 4);

        for (u64 i12 = 0; i12 < g_nF12; i12++) {
            u32 e12 = C12_0 - g_F12[i12];
            if ((e12 >> 30) & 1u) continue;
            u32 e12_1 = e12 + 0x40000000u;
            if ((S1(e12_1) - S1(e12)) != req_dS1_12) continue;
            if ((CH(e14_1, e13_1, e12_1) - CH(e14_0, e13_0, e12)) != req_dch11) continue;
            u32 a8 = e12 - a12 + t2_0;
            if ((e12_1 + t2_1) != (a8 + a12_1)) continue;
            u32 C11 = c11_base - CH(e14_0, e13_0, e12);
            u32 a7_base = s0_a10 + MJ(a10, a9, a8) - a11;
            u32 g9 = e13_0 - 2u*a9 - S1(e12) - K[9] + S0(a8);

            int nsib_q12 = 0, nsib_all = 0, min_diff = 32;
            for (u64 i11 = 0; i11 < g_nF11; i11++) {
                u32 e11 = C11 - g_F11[i11];
                if ((CH(e13_1, e12_1, e11) - CH(e13_0, e12, e11)) != req_dch10) continue;
                u32 a7 = e11 + a7_base, c6 = a10_m_s0a9 - MJ(a9, a8, a7);
                u32 g10 = g10_base - c6 - CH(e13_0, e12, e11);
                nsib_all++;
                int diff = __builtin_popcount((a8 ^ a7) ^ (~e12));
                if (diff < min_diff) min_diff = diff;
                u32 ql = g10 & 0x0FFFFFFFu;
                if ((ql == Q1_LO || ql == Q2_LO) && nsib_q12 < 8192) {
                    e11s[nsib_q12] = e11; a7s[nsib_q12] = a7; c6s[nsib_q12] = c6; g10s[nsib_q12] = g10;
                    nsib_q12++;
                }
            }
            if (nsib_all > 0) total_e12_valid++;
            if (nsib_q12 == 0) continue;
            q12_e12_hits++;

            /* Estimate mass landing inside Monster #1's EXACT k=5, k=6, k=7 Z-line AND Q1+Q2! */
            u64 rs = 0x21A001ULL ^ e12 ^ e13_0;
            u64 NS = 200000ULL;
            double s5 = 0, s6 = 0, s7 = 0;
            u32 sample_z = 0;
            for (u64 s = 0; s < NS; s++) {
                int si = (int)(sm64(&rs) % (u64)nsib_q12);
                u32 a2 = (u32)sm64(&rs);
                u32 e10 = a2 + c6s[si];
                if (((e10 >> 30) & 1u) != ((e11s[si] >> 30) & 1u)) continue;
                if (!inF10(g10s[si] - a2)) continue;
                u32 v = MJ(a8, a7s[si], a2) - CH(e12, e11s[si], e10);
                u32 Z = g9 + v;
                if (!sample_z) sample_z = Z;
                double d5 = exact_sl(Z - m1_Z_anc5, M1_MASK5);
                double d6 = exact_sl(Z - m1_Z_anc6, M1_MASK6);
                double d7 = exact_sl(Z - m1_Z_anc6, M1_MASK7);
                s5 += d5; s6 += d6; s7 += d7;
            }
            double sc = ((double)nsib_q12 * 4294967296.0) / (double)NS;
            double m5 = s5 * sc, m6 = s6 * sc, m7 = s7 * sc;
            int is_m1 = (e13_0 == M_E13 && e12 == m1_e12);
            if (is_m1) { m1_k5_full = m5; m1_k6_full = m6; m1_k7_full = m7; }
            else { tot_k5_other_full += m5; tot_k6_other_full += m6; tot_k7_other_full += m7; }

            if (is_m1 || m7 > 100000.0 || min_diff <= 8) {
                printf("  %s E13=%08x E12=%08x md=%2d nsib=%4d (inQ12=%4d) | g9=%08x (dZ=%08x pop=%2d) | k5=%6.2fM k6=%6.2fM k7=%6.2fM\n",
                       is_m1 ? "[M#1]" : "[OTH]", e13_0, e12, min_diff, nsib_all, nsib_q12,
                       g9, sample_z - m1_Z_anc5, __builtin_popcount(sample_z ^ m1_Z_anc5),
                       m5/1e6, m6/1e6, m7/1e6);
            }
        }
        free(e11s); free(a7s); free(c6s); free(g10s);
    }

    printf("\n=== SUMMARY (%.2fs) ===\n", now_sec() - t0);
    printf("  Total valid (E13, E12) pairs across %d compatible bases : %d (in Q1+Q2: %d)\n",
           ncompat, total_e12_valid, q12_e12_hits);
    printf("  Monster #1 alone (Q1+Q2, FULL) : k5=%.2fM | k6=%.2fM | k7=%.2fM\n",
           m1_k5_full/1e6, m1_k6_full/1e6, m1_k7_full/1e6);
    printf("  ALL OTHER (E13,E12) FREE BONUS : k5=%.4fM | k6=%.4fM | k7=%.4fM\n",
           tot_k5_other_full/1e6, tot_k6_other_full/1e6, tot_k7_other_full/1e6);
    free(g_F11); free(g_F12);
    return 0;
}
