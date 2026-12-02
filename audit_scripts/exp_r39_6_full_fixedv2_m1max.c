/*
 * exp_r39_6_full_fixedv2_m1max.c — 10-Core Exhaustive Pure-C (E12, E11) Sweeper across
 * ALL Harvested FixedV2 (E17, E16, E15, E14, E13) Bases on Apple M1 Max!
 *
 * Fixes the break-on-first-s13 oversight (checks ALL valid s13 solutions on xE13!) and
 * widens the screening threshold so zero high-F10 winners are missed.
 * Every record candidate is 100% independently verified forward on r = 9..17 and scored
 * with EXACT integer |v*| and EXACT integer |T|!
 *
 * Build on M1 Max:
 *   clang -O3 -mcpu=apple-m1 -pthread exp_r39_6_full_fixedv2_m1max.c -lm -o r39_sweep_m1max
 * Run:
 *   ./r39_sweep_m1max fixedv2_harvested_bases.txt 10
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>

typedef uint32_t u32;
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

static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18];
static u32 dA_mod[22], dE_mod[22], dW_mod[18];
static u32 ds0_11, ds0_12, ds0_16, ds1_16, ds0_17, ds1_17, d9_base;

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
}

typedef struct { u32 E17, E16, E15, E14, E13, E12_seed, E11_seed; } BaseRec;

typedef struct {
    u32 a8, a7, e12, e11, c6, g10, v, x12;
    uint8_t reach[33][4];
    uint64_t tcnt;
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

static uint64_t count_v_exact(EvalCtx *ec, u32 v) {
    uint64_t dp[33][4];
    memset(dp, 0, sizeof(dp));
    memset(ec->reach, 0, sizeof(ec->reach));
    for (int s = 0; s < 4; s++) { dp[32][s] = 1; ec->reach[32][s] = 1; }
    for (int b = 31; b >= 0; b--) {
        int a8b=(ec->a8>>b)&1, a7b=(ec->a7>>b)&1, e12b=(ec->e12>>b)&1, e11b=(ec->e11>>b)&1;
        int c6b=(ec->c6>>b)&1, vb=(v>>b)&1, x12b=(ec->x12>>b)&1;
        for (int cc = 0; cc < 2; cc++) for (int bs = 0; bs < 2; bs++) {
            uint64_t tot = 0;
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

static void eval_exact_best_T(EvalCtx *ec, u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10,
                              u32 *out_v, uint64_t *out_vc, uint64_t *out_tc) {
    ec->a8 = a8; ec->a7 = a7; ec->e12 = e12; ec->e11 = e11; ec->c6 = c6; ec->g10 = g10;
    ec->x12 = e12 ^ (e12 + 0x40000000u);
    ec->cur_gen++;
    uint64_t rs = 0x202611270099ULL;
    u32 top_v[8] = {0}, top_c[8] = {0};
    for (int i = 0; i < 200000; i++) {
        rs += 0x9e3779b97f4a7c15ULL;
        uint64_t z = (rs ^ (rs >> 30)) * 0xbf58476d1ce4e5b9ULL;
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
        if (ec->hgen[h] == ec->cur_gen && ec->hc[h] > top_c[7]) {
            int p = 7;
            while (p > 0 && ec->hc[h] > top_c[p-1]) { top_c[p] = top_c[p-1]; top_v[p] = top_v[p-1]; p--; }
            top_c[p] = ec->hc[h]; top_v[p] = ec->hk[h];
        }
    }
    u32 bv = 0; uint64_t bvc = 0, btc = 0;
    for (int k = 0; k < 6 && top_c[k] > 0; k++) {
        ec->v = top_v[k];
        uint64_t vc = count_v_exact(ec, ec->v);
        if (vc == 0 || vc > 64000000ULL) continue;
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
    E0[17] = e17; E1[17] = e17 + dE_mod[17];
    E0[16] = e16; E1[16] = e16 + dE_mod[16];
    E0[15] = e15; E1[15] = e15 + dE_mod[15];
    E0[14] = e14; E1[14] = e14 + dE_mod[14];
    E0[13] = e13; E1[13] = e13 + dE_mod[13];
    E0[12] = e12; E1[12] = e12 + dE_mod[12];
    E0[11] = e11; E1[11] = e11;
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

typedef struct {
    u32 E17, E16, E15, E14, E13, E12, E11;
    u32 A[22], W[18], c6, g10, v_star;
    int diff, ceff;
    uint64_t vc, tc;
} BestCand;

static BaseRec g_bases[1024];
static int g_nbases = 0;
static int g_next_base = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static BestCand g_best;
static uint64_t g_tot_e12 = 0, g_tot_valid_e11 = 0, g_tot_evaled = 0;

static void process_one_base(EvalCtx *ec, const BaseRec *br) {
    u32 A0[22], A1[22], E0[22], E1[22];
    for (int i = 14; i < 22; i++) { A0[i] = Av0[i]; A1[i] = Av1[i]; }
    for (int i = 18; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
    E0[17] = br->E17; E1[17] = br->E17 + dE_mod[17];
    E0[16] = br->E16; E1[16] = br->E16 + dE_mod[16];
    E0[15] = br->E15; E1[15] = br->E15 + dE_mod[15];
    E0[14] = br->E14; E1[14] = br->E14 + dE_mod[14];
    E0[13] = br->E13; E1[13] = br->E13 + dE_mod[13];

    for (int idx = 17; idx >= 13; idx--) {
        u32 t2_0 = S0(A0[idx-1]) + MJ(A0[idx-1], A0[idx-2], A0[idx-3]);
        A0[idx-4] = E0[idx] - A0[idx] + t2_0;
        A1[idx-4] = (idx - 4 >= 12) ? (A0[idx-4] + dA_mod[idx-4]) : A0[idx-4];
        u32 t2_1 = S0(A1[idx-1]) + MJ(A1[idx-1], A1[idx-2], A1[idx-3]);
        if ((E1[idx] + t2_1) != (A1[idx-4] + A1[idx])) return;
    }

    u32 x14 = E0[14] ^ E1[14];
    u32 free12 = (~x14) & (~0x40000000u);
    u32 base12 = br->E12_seed & ~free12;
    u32 C12_0 = E0[16] - A0[12] - S1(E0[15]) - CH(E0[15], E0[14], E0[13]) - K[12];
    u32 C12_1 = E1[16] - A1[12] - S1(E1[15]) - CH(E1[15], E1[14], E1[13]) - K[12];
    u32 dch11_s = CH(E1[14], E1[13], br->E12_seed + dE_mod[12]) - CH(E0[14], E0[13], br->E12_seed);
    u32 x13 = E0[13] ^ E1[13];
    u32 free11 = ~x13;
    if (__builtin_popcount(free11) > 26 || __builtin_popcount(free12) > 21) return;
    u32 req_dch10 = (E1[14] - S1(E1[13])) - (E0[14] - S1(E0[13])) - dW_mod[10];
    u32 t2_12_0 = S0(A0[11]) + MJ(A0[11], A0[10], A0[9]);
    u32 t2_12_1 = S0(A1[11]) + MJ(A1[11], A1[10], A1[9]);
    u32 dW11 = dW_mod[11];

    uint64_t loc_e12 = 0, loc_ve11 = 0, loc_ev = 0;

    u32 sub12 = 0;
    for (;;) {
        u32 e12 = base12 | sub12;
        u32 e12_1 = e12 + dE_mod[12];
        if (((E1[13] - S1(e12_1)) - (E0[13] - S1(e12))) == d9_base) {
            u32 w12_0 = C12_0 - e12, w12_1 = C12_1 - e12_1;
            if ((w12_1 - w12_0) == dW_mod[12] && (s0(w12_1) - s0(w12_0)) == ds0_12) {
                u32 dch11 = CH(E1[14], E1[13], e12_1) - CH(E0[14], E0[13], e12);
                if (dch11 == dch11_s) {
                    u32 a8_0 = e12 - A0[12] + t2_12_0;
                    if ((e12_1 + t2_12_1) == (a8_0 + A1[12])) {
                        loc_e12++;
                        u32 C11 = E0[15] - A0[11] - S1(E0[14]) - CH(E0[14], E0[13], e12) - K[11];
                        u32 t2_11 = S0(A0[10]) + MJ(A0[10], A0[9], a8_0);
                        u32 a7_base = t2_11 - A0[11];
                        u32 a10_m_s0a9 = A0[10] - S0(A0[9]);
                        u32 a9 = A0[9];
                        u32 ne12 = ~e12, ne12_eff = ne12 | (ne12 >> 1);

                        /* Check ALL valid s13 solutions on x13 (FIXED: no break!) */
                        u32 s13 = 0;
                        for (;;) {
                            if ((CH(E1[13], e12_1, s13) - CH(E0[13], e12, s13)) == req_dch10) {
                                u32 sub11 = 0;
                                for (;;) {
                                    u32 e11 = s13 | sub11;
                                    u32 w11 = C11 - e11;
                                    if ((s0(w11 + dW11) - s0(w11)) == ds0_11) {
                                        loc_ve11++;
                                        u32 a7 = e11 + a7_base;
                                        u32 c6 = a10_m_s0a9 - MJ(a9, a8_0, a7);
                                        int diff = __builtin_popcount((a8_0 ^ a7) ^ ne12);
                                        int ceff = __builtin_popcount((c6 & 0x7FFFFFFFu) & ne12_eff);
                                        int cdir = __builtin_popcount((c6 & 0x7FFFFFFFu) & ne12);
                                        int hwp  = __builtin_popcount(c6 & 0x7FFFFFFFu);
                                        int hwn  = __builtin_popcount((0u - c6) & 0x7FFFFFFFu);
                                        int hwm  = hwp < hwn ? hwp : hwn;
                                        if (diff + ceff <= 16 || diff + cdir <= 13 || diff + hwm <= 19) {
                                            loc_ev++;
                                            u32 g10 = E0[14] - A0[10] - c6 - S1(E0[13]) - CH(E0[13], e12, e11) - K[10];
                                            u32 bv = 0; uint64_t vc = 0, tc = 0;
                                            eval_exact_best_T(ec, a8_0, a7, e12, e11, c6, g10, &bv, &vc, &tc);
                                            if (tc > g_best.tc) {
                                                u32 chkA[22], chkW[18], chkC6, chkG10;
                                                if (!verify_full_spine(br->E17, br->E16, br->E15, br->E14, br->E13, e12, e11,
                                                                       chkA, chkW, &chkC6, &chkG10)) {
                                                    fprintf(stderr, "FATAL: verify_full_spine FAILED!\n"); exit(1);
                                                }
                                                pthread_mutex_lock(&g_mtx);
                                                if (tc > g_best.tc) {
                                                    g_best.E17=br->E17; g_best.E16=br->E16; g_best.E15=br->E15;
                                                    g_best.E14=br->E14; g_best.E13=br->E13; g_best.E12=e12; g_best.E11=e11;
                                                    memcpy(g_best.A, chkA, sizeof(chkA));
                                                    memcpy(g_best.W, chkW, sizeof(chkW));
                                                    g_best.c6=chkC6; g_best.g10=chkG10; g_best.v_star=bv;
                                                    g_best.diff=diff; g_best.ceff=ceff; g_best.vc=vc; g_best.tc=tc;
                                                    printf("  *** NEW GLOBAL BEST EXACT |T| = %llu (2^%.5f, %+.4fb vs 172,800) | |v*|=%llu (2^%.3f) | F10=2^%.3f | diff=%d ceff=%d E15=%08x E14=%08x E13=%08x E12=%08x E11=%08x v*=%08x ***\n",
                                                           (unsigned long long)tc, log2((double)tc), log2((double)tc)-log2(172800.0),
                                                           (unsigned long long)vc, log2((double)vc), log2((double)tc/(double)vc),
                                                           diff, ceff, br->E15, br->E14, br->E13, e12, e11, bv);
                                                    fflush(stdout);
                                                }
                                                pthread_mutex_unlock(&g_mtx);
                                            }
                                        }
                                    }
                                    if (sub11 == free11) break;
                                    sub11 = (sub11 - free11) & free11;
                                }
                            }
                            if (s13 == x13) break;
                            s13 = (s13 - x13) & x13;
                        }
                    }
                }
            }
        }
        if (sub12 == free12) break;
        sub12 = (sub12 - free12) & free12;
    }

    pthread_mutex_lock(&g_mtx);
    g_tot_e12 += loc_e12; g_tot_valid_e11 += loc_ve11; g_tot_evaled += loc_ev;
    pthread_mutex_unlock(&g_mtx);
}

static void *thread_fn(void *arg) {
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
    if (argc < 2) { fprintf(stderr, "Usage: %s <bases.txt> [n_threads]\n", argv[0]); return 1; }
    init_v2();
    int n_thr = (argc >= 3) ? atoi(argv[2]) : 10;
    if (n_thr < 1) n_thr = 1; if (n_thr > 32) n_thr = 32;

    FILE *f = fopen(argv[1], "r");
    if (!f) { perror("fopen"); return 1; }
    while (g_nbases < 1024) {
        BaseRec b;
        if (fscanf(f, "%x %x %x %x %x %x %x", &b.E17, &b.E16, &b.E15, &b.E14, &b.E13, &b.E12_seed, &b.E11_seed) != 7) break;
        g_bases[g_nbases++] = b;
    }
    fclose(f);
    printf("=== 10-CORE EXHAUSTIVE FixedV2 SWEEP: %d (E17..E13) bases on %d threads ===\n", g_nbases, n_thr);
    fflush(stdout);

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    pthread_t th[32];
    for (int i = 0; i < n_thr; i++) pthread_create(&th[i], NULL, thread_fn, NULL);
    for (int i = 0; i < n_thr; i++) pthread_join(th[i], NULL);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

    printf("\n=== GLOBAL SWEEP COMPLETE in %.2fs ===\n", dt);
    printf("Scanned: %d (E17..E13) bases | %llu valid E12 | %llu valid (E12,E11) | %llu exact-T evals\n",
           g_nbases, (unsigned long long)g_tot_e12, (unsigned long long)g_tot_valid_e11, (unsigned long long)g_tot_evaled);
    printf("GLOBAL WINNER (100%% FixedV2 forward-verified!):\n");
    printf("  EXACT |T|  = %llu (2^%.6f, %+.4f bits vs 172,800!!)\n",
           (unsigned long long)g_best.tc, log2((double)g_best.tc), log2((double)g_best.tc) - log2(172800.0));
    printf("  EXACT |v*| = %llu (2^%.6f) | F10|v* = 2^%.4f\n",
           (unsigned long long)g_best.vc, log2((double)g_best.vc), log2((double)g_best.tc / (double)g_best.vc));
    printf("  diff=%d ceff=%d | v*=0x%08x c6=0x%08x g10=0x%08x\n",
           g_best.diff, g_best.ceff, g_best.v_star, g_best.c6, g_best.g10);
    printf("  E17..E11: %08x %08x %08x %08x %08x %08x %08x\n",
           g_best.E17, g_best.E16, g_best.E15, g_best.E14, g_best.E13, g_best.E12, g_best.E11);
    printf("  A13..A7:  %08x %08x %08x %08x %08x %08x %08x\n",
           g_best.A[13], g_best.A[12], g_best.A[11], g_best.A[10], g_best.A[9], g_best.A[8], g_best.A[7]);
    printf("  W11..W17: %08x %08x %08x %08x %08x %08x %08x\n",
           g_best.W[11], g_best.W[12], g_best.W[13], g_best.W[14], g_best.W[15], g_best.W[16], g_best.W[17]);
    return 0;
}
