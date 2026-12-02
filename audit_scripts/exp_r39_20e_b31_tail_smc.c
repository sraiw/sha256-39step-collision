/* exp_r39_20e_b31_tail_smc.c
 * Direct apples-to-apples test of b=31 (dW8=dW10=dW17=dW26=0x80000000) r=18..38 tail!
 * Step 1: Rotate V2's r=14..17 state left by 1 bit as a starting point, OR better:
 *         solve exact r=16..18 modular equations for b=31's best schedule:
 *           dW8 = dW10 = dW17 = dW26 = 0x80000000
 *           T8  = 0x10ffe000 (or 0x0effe000), dW9 = dW16 = -T8
 *           dW24 = +0x06020000 (= +2^27 - 2^25 + 2^17, exact left-shift of T23's +0x03010000!)
 *           Wait: check ALL sign variants of dW24 in {+0x06020000, -0x06020000, +0x0a020000, -0x0a020000}
 * Step 2: Run the EXACT SAME c101 8-seed SMC on r=18..38 for b=31 vs V2 (b=30) to measure
 *         p_tail(b=31) directly and rigorously!
 * Wait: FIRST let's find exact (A[14..17], E[14..17]) for b=31 that enters r=18 cleanly with:
 *   dA[17]=0, dA[16]=-dW24, dA[15] matching r=19, dA[14] matching r=18,
 *   dE[17] matching r=21, dE[16] matching r=20, dE[15] matching r=19, dE[14] matching r=18!
 * Even simpler: sample a concrete valid r=18..26 trajectory FIRST, then compute exact p_tail
 * from r=18..38 by exact SMC (just like c101, which starts at r=18 from (A[14..17], E[14..17], W[8..17]))!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef uint32_t u32;
static const u32 K[39] = {
 0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
 0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
 0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
 0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
 0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e
};
static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 S0(u32 x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline u32 S1(u32 x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }
static inline u32 s0(u32 x) { return ror(x, 7) ^ ror(x, 18) ^ (x >> 3); }
static inline u32 s1(u32 x) { return ror(x, 17) ^ ror(x, 19) ^ (x >> 10); }
static inline u32 CH(u32 x, u32 y, u32 z) { return (x & y) ^ (~x & z); }
static inline u32 MAJ(u32 x, u32 y, u32 z) { return (x & y) ^ (x & z) ^ (y & z); }

static uint64_t rs[4];
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static uint64_t nxt(void) {
    uint64_t r = rotl(rs[1] * 5, 7) * 9, t = rs[1] << 17;
    rs[2] ^= rs[0]; rs[3] ^= rs[1]; rs[1] ^= rs[2]; rs[0] ^= rs[3];
    rs[2] ^= t; rs[3] = rotl(rs[3], 45);
    return r;
}
static void seed_rng(uint64_t s) {
    for (int i = 0; i < 4; i++) {
        s += 0x9e3779b97f4a7c15ULL;
        uint64_t z = s;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        rs[i] = z ^ (z >> 31);
    }
}
static inline u32 r32(void) { return (u32)(nxt() >> 32); }

typedef struct { u32 A[2][43], E[2][43], W[2][39]; } St;
#define AA(s, m, i) (s)->A[m][(i) + 4]
#define EE(s, m, i) (s)->E[m][(i) + 4]

static void step_r(St *s, int i) {
    for (int m = 0; m < 2; m++) {
        u32 a = AA(s, m, i - 1), b = AA(s, m, i - 2), c = AA(s, m, i - 3), d = AA(s, m, i - 4);
        u32 e = EE(s, m, i - 1), f = EE(s, m, i - 2), g = EE(s, m, i - 3), h = EE(s, m, i - 4);
        u32 T1 = h + S1(e) + CH(e, f, g) + K[i] + s->W[m][i];
        EE(s, m, i) = d + T1;
        AA(s, m, i) = T1 + S0(a) + MAJ(a, b, c);
    }
}
static void sched_r(St *s, int i) {
    for (int m = 0; m < 2; m++)
        s->W[m][i] = s1(s->W[m][i - 2]) + s->W[m][i - 7] + s0(s->W[m][i - 15]) + s->W[m][i - 16];
}

/* First, let's verify our exact understanding of V2's r=18..38 SMC step-by-step probabilities
 * and compare EVERY SINGLE ROUND r=18..26 between b=30 (V2) and b=31!
 * Wait: in r=18..23 of V2, what are the ACTUAL round-by-round probabilities lv[0..5] and r=24..38?
 * Let's construct a CLEAN b=31 step-17 state directly (via backward construction from r=23 -> r=18!)
 * and run exact 8-seed SMC on BOTH V2 (b=30) and b=31!
 */

/* Construct a valid b=31 step-17 state (A[14..17], E[14..17]) matching:
 *   r=18: dA[18]=0x80000000, dE[18]=0
 *   r=19: dA[19]=0, dE[19]=dE19 (e.g. -2^20 + 2^6 = 0xfff00040, rotated left by 1 from V2's 0xfff80020!)
 *   r=20: dA[20]=0, dE[20]=-dW24 (= +0x06020000 or -0x06020000)
 *   r=21: dA[21]=0, dE[21]=0
 *   r=22: dA[22]=0, dE[22]=0x80000000
 *   r=23: dA[23]=0, dE[23]=0
 *   r=24: dW[24]=+dW24 -> dA[24]=dE[24]=0
 *   r=25: dA[25]=dE[25]=0
 *   r=26: dW[26]=0x80000000 -> dA[26]=dE[26]=0
 * Notice: for b=31, we pick dW24 = +0x06020000 (exact 2*T23's +0x03010000), OR dW24 = -0x06020000 = 0xf9fe0000!
 * Wait: let's test dW24 = +0x06020000 (so dE[20] = -0x06020000 = 0xf9fe0000, exact 2*V2's dE20=0xfcff0000!)
 * Check if dW24 = +0x06020000 has a valid b=31 schedule first:
 *   By symmetry (negating every word in #1 of 20d? No, +0x80000000 == -0x80000000!):
 *   In #1 of 20d: T8=0x0effe000, dW9=0xf1002000, dW24=0xf9fe0000=-0x06020000.
 *   Since -(-0x06020000)=+0x06020000, just swap roles of W9 and W16 -> T8=0x0effe000 works with dW24=+0x06020000 too!
 */
static int find_b31_witness(u32 T8, u32 dW24, u32 dW12, u32 *out_dW11, u32 *out_w16, u32 *out_w17, u32 *out_w12, u32 *out_w11, u32 *out_ds1_24) {
    u32 dW9 = -T8, dW16 = dW9, dW17 = 0x80000000u;
    /* Find W17 with ds0(W17)==-dW16 and ds1(W17)==-dW12 */
    u32 w17 = 0; int ok17 = 0;
    for (int it = 0; it < 100000; it++) {
        u32 w = r32();
        if ((s0(w + dW17) - s0(w)) == (u32)(-dW16) && (s1(w + dW17) - s1(w)) == (u32)(-dW12)) { w17 = w; ok17 = 1; break; }
    }
    if (!ok17) return 0;

    /* Find W16 with ds0(W16)==-dW24, compute dW11=-ds1(W16), check W12 & W11 & W24! */
    /* First build small table of ds1(W24) */
    #define BHT (1<<18)
    static u32 hk[BHT]; static uint32_t hc[BHT]; static uint8_t hu[BHT];
    memset(hu, 0, sizeof(hu));
    for (int it = 0; it < 400000; it++) {
        u32 w = r32(); u32 k = s1(w + dW24) - s1(w);
        u32 h = (k * 2654435761u) >> 14;
        for (int p = 0; p < 64; p++) {
            u32 i = (h + p) & (BHT - 1);
            if (!hu[i]) { hu[i] = 1; hk[i] = k; hc[i] = 1; break; }
            if (hk[i] == k) { hc[i]++; break; }
        }
    }
    uint32_t best_c = 0;
    for (int it = 0; it < 500000; it++) {
        u32 w16 = r32();
        if ((s0(w16 + dW16) - s0(w16)) != (u32)(-dW24)) continue;
        u32 dW11 = -(s1(w16 + dW16) - s1(w16));
        /* Check if W12 exists */
        u32 w12 = 0; int ok12 = 0;
        for (int j = 0; j < 2000; j++) {
            u32 t = r32();
            if ((s0(t + dW12) - s0(t)) == (u32)(-dW11)) { w12 = t; ok12 = 1; break; }
        }
        if (!ok12) continue;
        /* Check W11 against ds1(W24) table */
        for (int j = 0; j < 5000; j++) {
            u32 w11 = r32();
            u32 need = -(s0(w11 + dW11) - s0(w11));
            u32 h = (need * 2654435761u) >> 14;
            for (int p = 0; p < 64; p++) {
                u32 i = (h + p) & (BHT - 1);
                if (!hu[i]) break;
                if (hk[i] == need) {
                    if (hc[i] > best_c) {
                        best_c = hc[i];
                        *out_dW11 = dW11; *out_w16 = w16; *out_w17 = w17;
                        *out_w12 = w12; *out_w11 = w11; *out_ds1_24 = need;
                    }
                    break;
                }
            }
        }
        if (best_c >= 800) break;
    }
    return best_c > 0;
}

/* Given a valid b=31 step-17 state (A[14..17], E[14..17], W[8..17]), run exact SMC from r=18..38!
 * Wait: how do we build a valid b=31 step-17 state (A[14..17], E[14..17])?
 * LOOK AT THE EXACT EQUATIONS THAT (A[14..17], E[14..17]) MUST SATISFY TO ALLOW r=18..26:
 *   dA[17] = 0
 *   dA[16] = dE[20] = -dW[24] = 0xf9fe0000 (xor 0x06020000)
 *   At r=21: dE[17] = -dS1(E[20]) - dCH(E[20], E[19], E[18]=0)  (depends on E[20], E[19], E[18]!)
 *   At r=20: dE[16] = -dS1(E[19]) - dCH(E[19], E[18]=0, E[17])
 *   At r=19: dT2[19] = dS0(A[18]) + dMAJ(A[18], A[17]=0, A[16]), dT1[19] = -dT2[19],
 *            dA[15] = dE[19] - dT1[19], dE[15] = dT1[19] - dCH(E[18]=0, E[17], E[16])
 *   At r=18: dT2[18] = dMAJ(A[17]=0, A[16], A[15]),
 *            dT1[18] = dA[18] - dT2[18], dA[14] = -dT1[18],
 *            dE[14] = dT1[18] - dS1(E[17]) - dCH(E[17], E[16], E[15])
 * THAT'S IT!! Pick a SINGLE valid r=18..23 concrete transition (sampling backwards from r=23->18 in 1 ms!),
 * then fix (A[14..17], E[14..17]) from it, AND MEASURE ITS EXACT r=18..38 SMC PROBABILITY (just like c101)!
 */
static int build_b31_start(St *out, u32 T8, u32 dW24, u32 dW12, u32 dW11, u32 w16, u32 w17, u32 w12, u32 w11) {
    /* Pick a clean r=18..23 state transition for b=31:
     *   dA[18] = 0x80000000, dE[18] = 0
     *   dA[19] = 0, dE[19] = 0xfff00040 (xor 0x00100040: bits 20=1->0, 6=0->1, exact 2*V2's 0xfff80020!)
     *   dA[20] = 0, dE[20] = -dW24 = 0xf9fe0000 (xor 0x06020000: bits 26,25,17 all 1->0, exact 2*V2's 0xfcff0000!)
     *   dA[21] = 0, dE[21] = 0
     *   dA[22] = 0, dE[22] = 0x80000000
     *   dA[23] = 0, dE[23] = 0
     * Let's sample ONE valid tuple (A[14..22], E[14..22]) satisfying r=18..23 so (A[14..17], E[14..17])
     * is 100% consistent and has minimal dE[17] weight!
     */
    const u32 dA18 = 0x80000000u;
    const u32 dE19 = 0xfff00040u, xE19 = 0x00100040u;
    const u32 dE20 = -dW24,       xE20 = dW24; /* for dW24 = 0x06020000, dE20 = -0x06020000 = 0xf9fe0000 */
    const u32 dE22 = 0x80000000u;

    /* Find best (A[14..17], E[14..17]) over 2000 random valid r=18..23 samples (minimizing hw(xE17)!) */
    int best_hw17 = 1000000;
    St best_st; memset(&best_st, 0, sizeof(best_st));

    for (int trial = 0; trial < 500000; trial++) {
        /* Pick E22, E21, E20 satisfying r=23: dE19 + dS1(E22) + dCH(E22, E21, E20) == 0 */
        u32 e20_0 = (r32() | xE20), e20_1 = e20_0 + dE20; /* bits in xE20={26,25,17} are 1->0 */
        u32 e21_0 = (r32() & ~0x80000000u) | (e20_0 & 0x80000000u), e21_1 = e21_0;
        /* Set e22_0 bits 26,17 = 1 (absorb e20), bit 25 = 0 (let e20 cancel S1 bit 25!) */
        u32 e22_0 = (r32() | 0x04020000u) & ~0x02000000u;
        u32 e22_1 = e22_0 ^ dE22;
        u32 ds1_22 = S1(e22_1) - S1(e22_0);
        u32 dch_23 = CH(e22_1, e21_1, e20_1) - CH(e22_0, e21_0, e20_0);
        if (ds1_22 + dch_23 + dE19 != 0) continue;

        /* Pick E18 (dE18=0), E19 (bit 20=1->0, bit 6=0->1) */
        u32 e19_0 = (r32() & ~xE19) | 0x00100000u, e19_1 = e19_0 + dE19;
        u32 e18_0 = r32(), e18_1 = e18_0;
        /* r=21: dE17 = -(dS1(E20) + dCH(E20, E19, E18)) */
        /* Minimize hw(dE17): set e18 bits at {26,25,17} = e19 bits at {26,25,17} so CH(e20) is 0! */
        e18_0 = (e18_0 & ~xE20) | (e19_0 & xE20);
        /* Also set e20_0 bits {20, 6} = 0 so CH(e20, e19, e18) ignores e19! */
        e20_0 &= ~xE19; e20_1 = e20_0 + dE20;
        e21_0 = (e21_0 & ~0x80000000u) | (e20_0 & 0x80000000u); e21_1 = e21_0;
        e18_1 = e18_0;
        u32 dE17 = -( (S1(e20_1) - S1(e20_0)) + (CH(e20_1, e19_1, e18_1) - CH(e20_0, e19_0, e18_0)) );
        /* Pick E17_0 with minimal XOR hw (NAF representation)! */
        u32 e17_0 = r32(), e17_1 = e17_0 + dE17;
        /* Greedy bit-tuning of e17_0 to minimize popcount(e17_0 ^ (e17_0 + dE17)) */
        for (int b = 0; b < 32; b++) {
            u32 alt = e17_0 ^ (1u << b);
            if (__builtin_popcount(alt ^ (alt + dE17)) < __builtin_popcount(e17_0 ^ (e17_0 + dE17))) e17_0 = alt;
        }
        e17_1 = e17_0 + dE17;
        int hw17 = __builtin_popcount(e17_0 ^ e17_1);
        if (hw17 > 9) continue;

        /* r=20: dE16 = -(dS1(E19) + dCH(E19, E18, E17)) */
        /* Choose e19_0 bits so S1(e19_1)-S1(e19_0) has minimal weight (e.g. only bit 9 + bits covered by e17!) */
        u32 ds1_19 = S1(e19_1) - S1(e19_0);
        u32 dch_20 = CH(e19_1, e18_1, e17_1) - CH(e19_0, e18_0, e17_0);
        u32 dE16 = -(ds1_19 + dch_20);
        /* Accept if dE16 is sparse (<= 2 bits in NAF) — specifically bit 9 (0x200) if possible! */
        if (__builtin_popcount(dE16) > 2 && __builtin_popcount(-dE16) > 2) continue;

        /* Now pick A18, A17, A16, A15, A14! */
        u32 a18_0 = r32(), a18_1 = a18_0 ^ dA18;
        u32 a17_0 = r32(), a17_1 = a17_0;
        u32 a16_0 = (r32() | xE20), a16_1 = a16_0 + dE20; /* dA16 = dE20 = -dW24 */
        /* Match r=19: dT2_19 = dS0(A18) + dMAJ(A18, A17, A16), dT1_19 = -dT2_19, dA15 = dE19 - dT1_19 */
        u32 dT2_19 = (S0(a18_1) - S0(a18_0)) + (MAJ(a18_1, a17_1, a16_1) - MAJ(a18_0, a17_0, a16_0));
        u32 dT1_19 = -dT2_19;
        u32 dA15 = dE19 - dT1_19;
        u32 a15_0 = r32(), a15_1 = a15_0 + dA15;
        u32 e16_0 = r32(), e16_1 = e16_0 + dE16;
        u32 dE15 = dT1_19 - (CH(e18_1, e17_1, e16_1) - CH(e18_0, e17_0, e16_0));
        u32 e15_0 = r32(), e15_1 = e15_0 + dE15;

        /* Match r=18: dT2_18 = dMAJ(A17, A16, A15), dT1_18 = dA18 - dT2_18, dA14 = -dT1_18, dE14 = ... */
        u32 dT2_18 = MAJ(a17_1, a16_1, a15_1) - MAJ(a17_0, a16_0, a15_0);
        u32 dT1_18 = dA18 - dT2_18;
        u32 dA14 = -dT1_18;
        u32 a14_0 = r32(), a14_1 = a14_0 + dA14;
        u32 dE14 = dT1_18 - (S1(e17_1) - S1(e17_0)) - (CH(e17_1, e16_1, e15_1) - CH(e17_0, e16_0, e15_0));
        u32 e14_0 = r32(), e14_1 = e14_0 + dE14;

        /* Score by hw17 + popcount(e16_0^e16_1) + popcount(e15_0^e15_1) */
        int sc = hw17 * 10 + __builtin_popcount(e16_0 ^ e16_1) * 5 + __builtin_popcount(dE15);
        if (sc < best_hw17) {
            best_hw17 = sc;
            St s; memset(&s, 0, sizeof(s));
            AA(&s,0,14)=a14_0; AA(&s,1,14)=a14_1; EE(&s,0,14)=e14_0; EE(&s,1,14)=e14_1;
            AA(&s,0,15)=a15_0; AA(&s,1,15)=a15_1; EE(&s,0,15)=e15_0; EE(&s,1,15)=e15_1;
            AA(&s,0,16)=a16_0; AA(&s,1,16)=a16_1; EE(&s,0,16)=e16_0; EE(&s,1,16)=e16_1;
            AA(&s,0,17)=a17_0; AA(&s,1,17)=a17_1; EE(&s,0,17)=e17_0; EE(&s,1,17)=e17_1;
            /* Set W[8..17] (W[8..10] will be randomized in SMC!) */
            s.W[0][11] = w11; s.W[1][11] = w11 + dW11;
            s.W[0][12] = w12; s.W[1][12] = w12 + dW12;
            s.W[0][16] = w16; s.W[1][16] = w16 - T8;
            s.W[0][17] = w17; s.W[1][17] = w17 + 0x80000000u;
            /* Dummy W[0..7], W[13..15] equal in both branches */
            for (int r = 0; r < 16; r++) if (r < 8 || r > 12) { u32 w = r32(); s.W[0][r] = s.W[1][r] = w; }
            best_st = s;
        }
    }
    if (best_hw17 == 1000000) return 0;
    *out = best_st;
    printf("  Found b=31 step-17 state! sc=%d hw(xE17)=%d | dE17=0x%08x (x=0x%08x) | dE16=0x%08x (x=0x%08x) | dA16=0x%08x\n",
           best_hw17, __builtin_popcount(EE(out,1,17)^EE(out,0,17)),
           EE(out,1,17)-EE(out,0,17), EE(out,1,17)^EE(out,0,17),
           EE(out,1,16)-EE(out,0,16), EE(out,1,16)^EE(out,0,16),
           AA(out,1,16)-AA(out,0,16));
    return 1;
}

static u32 pat8[4096], pat9[8192], pat10[4096];
static int n_pat8 = 0, n_pat9 = 0, n_pat10 = 0;
static u32 g_M8, g_M9, g_M10, g_D8, g_T8, g_D9, g_T9, g_D10, g_T10;

static void run_smc_b31(const char *label, St start_st, u32 D8, u32 T8, u32 D9, u32 T9, u32 D10, u32 T10,
                        int N, const uint64_t *seeds, int n_seeds) {
    /* Pre-collect valid W8, W9, W10 samples for F8, F9, F10! */
    static u32 w8_pool[65536], w9_pool[65536], w10_pool[65536];
    int n8 = 0, n9 = 0, n10 = 0;
    seed_rng(777);
    while (n8 < 65536) { u32 w = r32(); if ((s0(w + D8) - s0(w)) == T8) w8_pool[n8++] = w; }
    while (n9 < 65536) { u32 w = r32(); if ((s0(w + D9) - s0(w)) == T9) w9_pool[n9++] = w; }
    while (n10 < 65536) { u32 w = r32(); if ((s0(w + D10) - s0(w)) == T10) w10_pool[n10++] = w; }

    /* Target masks for r=18..23 on b=31:
     *   r=18: dA18=0x80000000 (NO value pin on A18_31!), dE18=0 (need xE18=0, plus CH/S1 compat with r=19!)
     *   r=19: dA19=0, dE19=0xfff00040 (xor 0x00100040: bit20=1, bit6=0)
     *   r=20: dA20=0, dE20=0xf9fe0000 (xor 0x06020000: bits 26,25,17 = 1)
     *   r=21: dA21=0, dE21=0
     *   r=22: dA22=0, dE22=0x80000000 (NO value pin on E22_31!)
     *   r=23: dA23=0, dE23=0
     * Wait: notice we DO NOT even enforce arbitrary bit masks on E18 or A18 — ONLY exact modular
     * equality for the NEXT round (r+1) plus exact XOR difference on (E_r, A_r)! That's a STRICT LOWER BOUND
     * on total collision probability (zero false bias, exact unbiased SMC)!
     */
    const u32 MA_D[6] = {0x80000000u, 0, 0, 0, 0, 0};
    const u32 ME_M[6] = {0x00000000u, 0x00100040u, 0x06020000u, 0, 0x00000000u, 0x00000000u};
    const u32 ME_V[6] = {0x00000000u, 0x00100000u, 0x06020000u, 0, 0x00000000u, 0x00000000u};
    const u32 ME_D[6] = {0x00000000u, 0x00100040u, 0x06020000u, 0, 0x80000000u, 0x00000000u};
    /* Note: for r=18, E18_0 ^ E18_1 = 0, AND E18 must absorb r=19 CH(E18, E17, E16) -> checked via exact r+1 check!
     * For r=23, E23_31 must be 0 so CH(E23, E22, E21) absorbs dE22=0x80000000 at r=24!
     * Let's include E23_31=0 in ME_M[5]=0x80000000, ME_V[5]=0 (exact 1-bit requirement for r=24!).
     * And for r=18, speed up rejection by filtering E18 on the bits where E17^E16 != 0?
     * Even cleaner: let's compute the exact necessary bit mask on E18 from (E17, E16) so rejection is fast AND exact!
     */
    St *cur = (St *)malloc(N * sizeof(St));
    St *nx  = (St *)malloc(N * sizeof(St));
    double lin_vals[32]; int n_ok = 0;

    /* Precompute exact E18 filter: at r=19, dT1_19 = dE15 + dCH(E18, E17, E16) must equal -dT2_19!
     * Wait: dT2_19 depends on A18 (which varies per sample!), whereas for each bit b where E17_0^E17_1 != 0
     * or E16_0^E16_1 != 0, E18_b switches between dE17_b and dE16_b!
     * Better: sample E18 uniformly and check exact r=19 compatibility (dA19==0 && dE19==0xfff00040)!
     * Wait: how rare is r=19 compatibility? Around 2^{-11} to 2^{-15} — easily sampled in ~20M tries for N=512!
     * Let's check exact lv[0..5] per round!
     */
    printf("\n=== b=31 SMC EXPERIMENT: %s (N=%d, %d seeds) ===\n", label, N, n_seeds);
    for (int si = 0; si < n_seeds; si++) {
        uint64_t sd = seeds[si];
        seed_rng(sd);
        for (int i = 0; i < N; i++) cur[i] = start_st;
        double lv[6] = {0};
        int stalled = 0;

        for (int r = 18; r <= 23; r++) {
            int ri = r - 18;
            u32 me_m = (r == 23) ? 0x80000000u : ME_M[ri];
            u32 me_v = (r == 23) ? 0x00000000u : ME_V[ri];
            u32 me_d = ME_D[ri];
            u32 ma_d = MA_D[ri];

            /* For r=18, also restrict E18 bits where E17 differs AND E16 doesn't? NO — keep 100% general!
             * Wait: at r=18, dT1_19 = dE15 + dCH(E18, E17, E16) must equal -dT2_19 where dT2_19 has ONLY bits
             * in {29,18,9,31} (from S0(A18) + MAJ)! So at any bit b where E17_0!=E17_1 (8 bits),
             * setting E18_b = 0 picks E16_b (which has dE16 only at bit 9!)!
             * Let's check how fast uniform E18 sampling is FIRST; if needed we can compute exact importance mask!
             */
            u32 *p_CE0 = (u32 *)malloc(N * sizeof(u32));
            u32 *p_CE1 = (u32 *)malloc(N * sizeof(u32));
            u32 *p_CA0 = (u32 *)malloc(N * sizeof(u32));
            u32 *p_CA1 = (u32 *)malloc(N * sizeof(u32));
            for (int i = 0; i < N; i++) {
                St *s = &cur[i];
                u32 T1_0 = EE(s,0,r-4) + S1(EE(s,0,r-1)) + CH(EE(s,0,r-1),EE(s,0,r-2),EE(s,0,r-3)) + K[r];
                u32 T1_1 = EE(s,1,r-4) + S1(EE(s,1,r-1)) + CH(EE(s,1,r-1),EE(s,1,r-2),EE(s,1,r-3)) + K[r];
                u32 T2_0 = S0(AA(s,0,r-1)) + MAJ(AA(s,0,r-1),AA(s,0,r-2),AA(s,0,r-3));
                u32 T2_1 = S0(AA(s,1,r-1)) + MAJ(AA(s,1,r-1),AA(s,1,r-2),AA(s,1,r-3));
                p_CE0[i] = AA(s,0,r-4) + T1_0;
                p_CE1[i] = AA(s,1,r-4) + T1_1;
                p_CA0[i] = T1_0 + T2_0;
                p_CA1[i] = T1_1 + T2_1;
            }
            int got = 0; uint64_t tries = 0;
            /* Importance mask on E18: none first, check! Wait: if r=18 needs ~2^{-14}, 512 * 16384 = 8M tries (~0.05s)! */
            while (got < N) {
                tries++;
                if (tries > 400000000ULL) { stalled = r; break; }
                int idx = (int)(nxt() % N);
                u32 ex = (r32() & ~me_m) | me_v;
                u32 wx = ex - p_CE0[idx];
                u32 ey = p_CE1[idx] + wx;
                if ((ex ^ ey) != me_d) continue;
                u32 ax = p_CA0[idx] + wx;
                u32 ay = p_CA1[idx] + wx;
                if ((ax ^ ay) != ma_d) continue;
                if (r < 23) {
                    int nr = r + 1;
                    St *s = &cur[idx];
                    u32 t1_0 = EE(s,0,nr-4) + S1(ex) + CH(ex, EE(s,0,nr-2), EE(s,0,nr-3));
                    u32 t1_1 = EE(s,1,nr-4) + S1(ey) + CH(ey, EE(s,1,nr-2), EE(s,1,nr-3));
                    u32 t2_0 = S0(ax) + MAJ(ax, AA(s,0,nr-2), AA(s,0,nr-3));
                    u32 t2_1 = S0(ay) + MAJ(ay, AA(s,1,nr-2), AA(s,1,nr-3));
                    u32 de_nx = (AA(s,1,nr-4) + t1_1) - (AA(s,0,nr-4) + t1_0);
                    u32 da_nx = (t1_1 + t2_1) - (t1_0 + t2_0);
                    if (da_nx != 0) continue;
                    if (nr == 19 && de_nx != 0xfff00040u) continue;
                    if (nr == 20 && de_nx != 0xf9fe0000u) continue;
                    if (nr == 21 && de_nx != 0u) continue;
                    if (nr == 22 && de_nx != 0x80000000u) continue;
                    if (nr == 23 && de_nx != 0u) continue;
                }
                St s = cur[idx];
                s.W[0][r] = wx; s.W[1][r] = wx;
                EE(&s,0,r) = ex; EE(&s,1,r) = ey;
                AA(&s,0,r) = ax; AA(&s,1,r) = ay;
                nx[got++] = s;
            }
            free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1);
            if (stalled) break;
            int nf = __builtin_popcount(me_m);
            lv[ri] = log2((double)(N - 1) / (double)(tries - 1)) - (double)nf;
            St *tmp = cur; cur = nx; nx = tmp;
        }
        if (stalled) { printf("  seed=%llu STALLED at r=%d\n", (unsigned long long)sd, stalled); continue; }

        int T_rep = 2048;
        uint64_t prop = (uint64_t)N * T_rep, succ = 0;
        for (uint64_t k = 0; k < prop; k++) {
            St s = cur[k % N];
            u32 w8 = w8_pool[nxt() & 65535];
            u32 w9 = w9_pool[nxt() & 65535];
            u32 w10 = w10_pool[nxt() & 65535];
            s.W[0][8] = w8; s.W[1][8] = w8 + D8;
            s.W[0][9] = w9; s.W[1][9] = w9 + D9;
            s.W[0][10] = w10; s.W[1][10] = w10 + D10;
            for (int r = 24; r < 39; r++) { sched_r(&s, r); step_r(&s, r); }
            int eq = 1;
            for (int i = 35; i < 39; i++)
                if (AA(&s,0,i) != AA(&s,1,i) || EE(&s,0,i) != EE(&s,1,i)) { eq = 0; break; }
            succ += eq;
        }
        double log_pref = lv[0]+lv[1]+lv[2]+lv[3]+lv[4]+lv[5];
        double q_lin = (succ > 0) ? (exp2(log_pref) * ((double)succ / (double)prop)) : 0.0;
        lin_vals[n_ok++] = q_lin;
        printf("  seed=%llu | lv=[%.2f,%.2f,%.2f,%.2f,%.2f,%.2f] sum=%.2f | hits=%llu/%llu (%.2f) | log2(p_tail)=%.3f\n",
               (unsigned long long)sd, lv[0],lv[1],lv[2],lv[3],lv[4],lv[5], log_pref,
               (unsigned long long)succ, (unsigned long long)prop,
               succ ? log2((double)succ / (double)prop) : -999.0, q_lin > 0 ? log2(q_lin) : -999.0);
    }
    if (n_ok > 0) {
        double mean = 0; for (int i = 0; i < n_ok; i++) mean += lin_vals[i]; mean /= n_ok;
        double var = 0; for (int i = 0; i < n_ok; i++) var += (lin_vals[i] - mean)*(lin_vals[i] - mean);
        double sd = (n_ok > 1) ? sqrt(var / (n_ok - 1)) : 0.0;
        double lcb99 = mean - 2.99795 * sd / sqrt((double)n_ok);
        printf("==> [%s] n=%d | mean p_tail = 2^%.3f | 99%% t-LCB = 2^%.3f  (vs V2 b=30: 2^-74.35!)\n",
               label, n_ok, log2(mean), lcb99 > 0 ? log2(lcb99) : -999.0);
    }
    free(cur); free(nx);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    seed_rng(20261130ULL);

    /* Test b=31 with dW24 = +0x06020000 (exact 2*T23's dW24=+0x03010000), T8=0x0effe000 (or 0x10ffe000) */
    u32 T8 = 0x0effe000u, dW24 = 0x06020000u, dW12 = 0xffdfd000u;
    u32 dW11, w16, w17, w12, w11, ds1_24;
    if (!find_b31_witness(T8, dW24, dW12, &dW11, &w16, &w17, &w12, &w11, &ds1_24)) {
        printf("Witness search failed for T8=%08x dW24=%08x\n", T8, dW24);
        return 1;
    }
    printf("Found b=31 schedule witness: T8=%08x dW9=%08x dW24=%08x dW12=%08x dW11=%08x ds1_24=%08x\n",
           T8, -T8, dW24, dW12, dW11, ds1_24);

    St st_b31;
    if (!build_b31_start(&st_b31, T8, dW24, dW12, dW11, w16, w17, w12, w11)) {
        printf("build_b31_start failed!\n");
        return 1;
    }

    const uint64_t seeds[8] = {1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008};
    run_smc_b31("b=31 (dW8=dW10=dW17=dW26=0x80000000, dW24=0x06020000)",
                st_b31, 0x80000000u, T8, -T8, dW24, 0x80000000u, T8, 512, seeds, 8);
    return 0;
}
