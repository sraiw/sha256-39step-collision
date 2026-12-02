// c92_tail_relax_and_spine.c:
// 1) Exact step-by-step SMC breakdown of tail18 (r = 18..38) comparing:
//    (A) T23.dat full CONDs (with DIFFROW=20, RELAX_TAIL=1)
//    (B) r39tail.py minimal conditions (on T23.dat spine AND on r39tail.py CV_V2 spine)
//    (C) Ultra-relaxed modular-only conditions on rows 18..23 (allowing ALL carry chains in E19, E20, E22!)
// 2) Spine re-optimization: vary free bits of A[14], E[14], A[15], E[15] (preserving signed diffs and
//    row-16/17/18 compatibility) and measure |G16|, |G17|, |G18| (exact) and tail18!
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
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

static u32 D8 = 0x40000000, T8 = 0x087ff000;
static u32 D9 = 0xf7801000, T9 = 0x03010000; // Wait: check sign convention!
static inline int inF8(u32 w) { return (s0(w + D8) - s0(w)) == T8; }
static inline int inF9(u32 w) { return (s0(w + D9) - s0(w)) == T9; }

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

// Build start state from (cv, mx, my) through step 17
static St build_start(const u32 cv[8], const u32 mx[16], const u32 my[16]) {
    St s;
    memset(&s, 0, sizeof(s));
    for (int m = 0; m < 2; m++) {
        for (int j = 0; j < 4; j++) {
            AA(&s, m, -1 - j) = cv[j];
            EE(&s, m, -1 - j) = cv[4 + j];
        }
        for (int i = 0; i < 16; i++) s.W[m][i] = (m == 0) ? mx[i] : my[i];
    }
    for (int r = 0; r < 18; r++) {
        if (r >= 16) sched_r(&s, r);
        step_r(&s, r);
    }
    return s;
}

// Precompute F8 and F9 lookup tables over active bits (from r39tail.py: MASK8=0xCC19E60C, MASK9=0xF9983C0F)
static u32 pat8[2048], pat9[4096];
static int n_pat8 = 0, n_pat9 = 0;
static const u32 MASK8 = 0xCC19E60C, MASK9 = 0xF9983C0F;

static void init_f89(void) {
    u32 sub = 0;
    do {
        if (inF8(sub)) pat8[n_pat8++] = sub;
        sub = (sub - MASK8) & MASK8;
    } while (sub != 0);
    sub = 0;
    do {
        if (inF9(sub)) pat9[n_pat9++] = sub;
        sub = (sub - MASK9) & MASK9;
    } while (sub != 0);
}

// Row masks for m=0 (X) and m=1 (Y):
// Note: in r39tail.py, MY = MX + DL, so Y - X = DL.
// Check: in r39tail.py:
// CA[18]: bit 30 is 'u' -> X has 1, Y has 0 (so Y - X = -2^30 = 0xC0000000)
// CE[19]: bit 19 is 'u' (X=1,Y=0), bit 5 is 'n' (X=0,Y=1) -> Y - X = -2^19 + 2^5 = 0xfff80020
// CE[20]: bits 25,24,16 are 'u' -> Y - X = -0x03010000 = 0xfcff0000
// CE[22]: bit 30 is 'u' -> Y - X = -2^30 = 0xC0000000
// Wait: what if we ONLY require exact modular differences on E[18..23] and A[18..23]?
// Mode 0: r39tail.py exact (signed bit masks on A18, E18..23 + 9 LIN on row 18 + lookahead)
// Mode 1: Drop ALL bit-level XOR/sign masks on E19, E20, E22, E23 (ONLY require modular diff dE and dA = 0 on 19..23, and dA18 = -2^30 or +2^30, dE18 = 0)!
//         Plus lookahead: require next step's dA_{r+1} == 0 (for r=18..22)!
// Wait: at row r, E0[r] = CE0 + w, E1[r] = CE1 + w, so E1[r] - E0[r] = CE1 - CE0 is INDEPENDENT of w!
// Only the XOR (E0[r] ^ E1[r]) depends on w (via carries), and S1(E1[r]) - S1(E0[r]) + CH(...) depends on w!
// So in Mode 1 (modular-only), at row r we ONLY require:
//   - dW[r] == 0 (already guaranteed by dsch == 0)
//   - At row r, we choose w so that step r+1 has dA[r+1] == 0 (and at r=18, A1[18]-A0[18] == -2^30 is already guaranteed by row 17, and dE[18]==0 is already guaranteed!).
//   - And at row 23, we require dE[23] == 0 (already guaranteed by row 22!), and step 24..38 produces full collision!
// WAIT A SECOND! Let's check what happens at EACH row r = 18..23 under Mode 0 vs Mode 1!

// Exact modular-only lookahead: at row r (18..22), does choosing w make dA[r+1] == 0 (and dE[r+1] == target_dE[r+1] for r=18..22)?
// Wait: for a local collision at 24, 26:
//   W[24] has dW[24] = +0x03010000 (from W1[24] - W0[24] = s0(W1[9]) - s0(W0[9]) = T9 = +0x03010000)!
//   For E[24] to have dE[24] = 0 and A[24] to have dA[24] = 0:
//     E[24] = A[20] + E[20] + S1(E[23]) + CH(E[23], E[22], E[21]) + K[24] + W[24].
//     Since dA[20] = 0, dE[23] = 0, dE[21] = 0, dE[22] = -2^30 (or any diff cancelling in CH? Wait: CH(E23, E22, E21) has diff 0 iff E23[b]=0 where dE22[b]!=0!),
//     we need dE[20] + dW[24] == 0 -> dE[20] == -0x03010000 (mod 2^32)!!
//     And for E[26] to have dE[26] = 0:
//     E[26] = A[22] + E[22] + S1(E[25]) + CH(...) + K[26] + W[26].
//     Since dW[26] = +0x40000000 (Wait: let's check sign of dW[26]!), we need dE[22] == -dW[26] (mod 2^32)!!
//     AND at step 21: dE[21] = 0, dA[21] = 0 -> requires dE[17] + dS1(E20) + dCH(E20, E19, E18) == 0!
//     AND at step 22: dA[22] = 0 -> requires dA[18] + dE[22] == 0 (since A[22] = E[22] - A[18] + T2(22) and dT2(22) = 0)!
//     SO dA[18] MUST equal dE[22] == -dW[26] (mod 2^32)!
//     AND at step 23: dE[23] = 0 -> requires dE[19] + dS1(E22) + dCH(E22, E21, E20) == 0!
//     Notice that dE[19] is NOT forced to be 0xfff80020 unless dS1(E22) = -0xfff80020! Wait: S1(E22) with dE[22] = -2^30 has bit 30 rotated by 6,11,25 -> bits 24, 19, 5!
//     Bit 24 of dS1(E22) is cancelled by CH(E22, E21, E20) or bit 19, 5 by dE[19]!
//     WHOA!! That means dE[19] ONLY needs to be ANY value cancelled by dS1(E22) + dCH(E22, E21, E20) — wait: dE[19] CAN have DIFFERENT signs on bits 24, 19, 5 (4 or 8 possible values of dE[19]!) depending on E22[30] and E20!

// Let's test Mode 0 (r39tail.py exact) vs Mode 1 (MODULAR-ONLY on rows 18..23: allow ANY E[19], ANY carry-chain of E[20] with dE[20]=-dW24, ANY carry-chain of E[22] with dE[22]=-dW26, only enforce dA[19..23]=0, dE[21]=0, dE[23]=0)!

typedef struct {
    u32 m, v, d; // (x & m) == v and (x ^ y) == d
} Cell;

static int cok(Cell c, u32 x, u32 y) {
    return ((x & c.m) == c.v) && ((x ^ y) == c.d);
}

static void run_smc(const char *label, St start_st, int mode, int N, int n_seeds) {
    // Check dW24 and dW26 signs from start_st:
    // In start_st, W[1][r] - W[0][r]:
    // dW[8] = +0x40000000 -> T8 = +0x087ff000
    // dW[9] = +0xf7801000 -> T9 = +0x03010000 = dW[24]
    // dW[10] = +0xc0000000 -> dW[26] = +0x40000000 (wait: W[26] = s1(W24) + W19 + s0(W11) + W10; let's verify from known answer!)
    // Exact r39tail.py cells:
    Cell CAr[24], CEr[24];
    for (int r = 18; r < 24; r++) { CAr[r] = (Cell){0,0,0}; CEr[r] = (Cell){0,0,0}; }
    // CA[18]: bit 30 is 'u' (m=1<<30, v=1<<30, d=1<<30)
    CAr[18] = (Cell){0x40000000, 0x40000000, 0x40000000};
    // CE[18]: "0=======0=====100==000=0=======0"
    // bit 31=0, bit 23=0, bit 17=1, bit 16=0, bit 15=0, bit 12=0, bit 11=0, bit 10=0, bit 8=0, bit 0=0
    CEr[18] = (Cell){0x80839d01, 0x00020000, 0x00000000};
    // CE[19]: bit 19='u', bit 5='n'
    CEr[19] = (Cell){0x00080020, 0x00080000, 0x00080020};
    // CE[20]: bits 25,24,16='u'
    CEr[20] = (Cell){0x03010000, 0x03010000, 0x03010000};
    // CE[22]: bit 30='u'
    CEr[22] = (Cell){0x40000000, 0x40000000, 0x40000000};
    // CE[23]: bit 30='0'
    CEr[23] = (Cell){0x40000000, 0x00000000, 0x00000000};

    // Required modular diffs Y - X for Mode 1 (modular-only):
    u32 dE20_req = (u32)(-0x03010000); // = 0xfcff0000 (cancels dW24 = +0x03010000)
    u32 dE22_req = 0xC0000000;         // = -2^30 (cancels dW26 = +0x40000000 and dA18 = -2^30)
    // Note: in Mode 2, ALSO allow dE19 to be ANY value (don't restrict E19 at all except dA19=0 and dA20=0, dE20=dE20_req!)

    St *cur = malloc(sizeof(St) * N);
    St *nx = malloc(sizeof(St) * N);
    double sum_tail = 0.0;
    double stage_sum[7] = {0};

    for (int sd = 1; sd <= n_seeds; sd++) {
        seed_rng(1000ULL + sd);
        for (int i = 0; i < N; i++) cur[i] = start_st;
        double lv[7] = {0};
        int stalled = 0;

        for (int r = 18; r <= 23; r++) {
            // Precompute parent constants
            u32 *p_CE0 = malloc(sizeof(u32)*N), *p_CE1 = malloc(sizeof(u32)*N);
            u32 *p_CA0 = malloc(sizeof(u32)*N), *p_CA1 = malloc(sizeof(u32)*N);
            u32 *p_dsch = malloc(sizeof(u32)*N);
            for (int i = 0; i < N; i++) {
                St *p = &cur[i];
                u32 dsch = (s1(p->W[1][r-2]) + p->W[1][r-7] + s0(p->W[1][r-15]))
                         - (s1(p->W[0][r-2]) + p->W[0][r-7] + s0(p->W[0][r-15]));
                if (r == 23) dsch = (s1(p->W[1][21]) + p->W[1][16] + T8) - (s1(p->W[0][21]) + p->W[0][16]);
                u32 T1_0 = EE(p,0,r-4) + S1(EE(p,0,r-1)) + CH(EE(p,0,r-1),EE(p,0,r-2),EE(p,0,r-3)) + K[r];
                u32 T1_1 = EE(p,1,r-4) + S1(EE(p,1,r-1)) + CH(EE(p,1,r-1),EE(p,1,r-2),EE(p,1,r-3)) + K[r];
                u32 T2_0 = S0(AA(p,0,r-1)) + MAJ(AA(p,0,r-1),AA(p,0,r-2),AA(p,0,r-3));
                u32 T2_1 = S0(AA(p,1,r-1)) + MAJ(AA(p,1,r-1),AA(p,1,r-2),AA(p,1,r-3));
                p_dsch[i] = dsch;
                p_CE0[i] = AA(p,0,r-4) + T1_0;
                p_CE1[i] = AA(p,1,r-4) + T1_1 + dsch;
                p_CA0[i] = T1_0 + T2_0;
                p_CA1[i] = T1_1 + T2_1 + dsch;
            }
            uint64_t tries = 0;
            int got = 0;
            while (got < N) {
                if (tries > (1ULL << 30)) { stalled = r; break; }
                int idx = (int)(nxt() % N);
                tries++;
                if (p_dsch[idx] != 0) continue; // dW[r] must be 0
                u32 wx = r32();
                u32 ex = p_CE0[idx] + wx, ey = p_CE1[idx] + wx;
                u32 ax = p_CA0[idx] + wx, ay = p_CA1[idx] + wx;

                if (mode == 0) {
                    // r39tail.py exact conditions + 1-step lookahead (dA_{r+1} == 0, dE_{r+1} compatible)
                    if (!cok(CAr[r], ax, ay) || !cok(CEr[r], ex, ey)) continue;
                    if (r == 18) {
                        St *p = &cur[idx];
                        // 9 LIN conditions from r39tail.py
                        if ((((AA(p,0,17)>>16) ^ (ax>>16)) & 1) != 0) continue;
                        if ((((AA(p,0,17)>>24) ^ (ax>>24)) & 1) != 0) continue;
                        if ((((AA(p,0,17)>>26) ^ (ax>>26)) & 1) != 0) continue;
                        if ((((AA(p,0,17)>>30) ^ (ax>>30)) & 1) != 0) continue;
                        if ((((ax>>10) ^ (AA(p,0,17)>>21)) & 1) != 0) continue; // note: r39tail.py LIN[4]=(0,18,10,0,17,21,0)
                        if ((((ax>>7) ^ (ax>>19)) & 1) != 1) continue;
                        if ((((ax>>9) ^ (ax>>18)) & 1) != 1) continue;
                        if ((((EE(p,0,17)>>5) ^ (ex>>5)) & 1) != 0) continue;
                        if ((((EE(p,0,17)>>19) ^ (ex>>19)) & 1) != 0) continue;
                    }
                    // Lookahead: check dA[r+1] == 0 and dE[r+1] == required mod diff
                    if (r < 23) {
                        St *p = &cur[idx];
                        int nr = r + 1;
                        u32 t1_0 = EE(p,0,nr-4) + S1(ex) + CH(ex, EE(p,0,nr-2), EE(p,0,nr-3)) + K[nr];
                        u32 t1_1 = EE(p,1,nr-4) + S1(ey) + CH(ey, EE(p,1,nr-2), EE(p,1,nr-3)) + K[nr];
                        u32 de_nx = (AA(p,1,nr-4) + t1_1) - (AA(p,0,nr-4) + t1_0);
                        u32 t2_0 = S0(ax) + MAJ(ax, AA(p,0,nr-2), AA(p,0,nr-3));
                        u32 t2_1 = S0(ay) + MAJ(ay, AA(p,1,nr-2), AA(p,1,nr-3));
                        u32 da_nx = (t1_1 + t2_1) - (t1_0 + t2_0);
                        if (da_nx != 0) continue;
                        u32 req_de = (nr == 19) ? 0xfff80020 : (nr == 20) ? dE20_req : (nr == 22) ? dE22_req : 0;
                        if (de_nx != req_de) continue;
                    }
                } else {
                    // Mode 1: MODULAR-ONLY on rows 18..23!
                    // Row 18: ONLY require dA[18] = -2^30 (already true) & dE[18] = 0 (already true) & lookahead dA[19] = 0!
                    // Row 19: ONLY require dA[19] = 0 & lookahead dA[20] = 0 & dE[20] = dE20_req (NO bit mask on E19!)
                    // Row 20: ONLY require dA[20] = 0 & dE[20] = dE20_req & lookahead dA[21] = 0 & dE[21] = 0 (NO bit mask on E20 — allows ALL carry chains!)
                    // Row 21: ONLY require dA[21] = 0 & dE[21] = 0 & lookahead dA[22] = 0 & dE[22] = dE22_req
                    // Row 22: ONLY require dA[22] = 0 & dE[22] = dE22_req & lookahead dA[23] = 0 & dE[23] = 0 (NO bit mask on E22!)
                    // Row 23: ONLY require dA[23] = 0 & dE[23] = 0 (NO bit mask on E23!)
                    if (r == 18) {
                        if ((ay - ax) != 0xC0000000 || ex != ey) continue;
                    } else if (r == 19) {
                        if (ax != ay) continue;
                    } else if (r == 20) {
                        if (ax != ay || (ey - ex) != dE20_req) continue;
                    } else if (r == 21) {
                        if (ax != ay || ex != ey) continue;
                    } else if (r == 22) {
                        if (ax != ay || (ey - ex) != dE22_req) continue;
                    } else if (r == 23) {
                        if (ax != ay || ex != ey) continue;
                    }
                    if (r < 23) {
                        St *p = &cur[idx];
                        int nr = r + 1;
                        u32 t1_0 = EE(p,0,nr-4) + S1(ex) + CH(ex, EE(p,0,nr-2), EE(p,0,nr-3)) + K[nr];
                        u32 t1_1 = EE(p,1,nr-4) + S1(ey) + CH(ey, EE(p,1,nr-2), EE(p,1,nr-3)) + K[nr];
                        u32 de_nx = (AA(p,1,nr-4) + t1_1) - (AA(p,0,nr-4) + t1_0);
                        u32 t2_0 = S0(ax) + MAJ(ax, AA(p,0,nr-2), AA(p,0,nr-3));
                        u32 t2_1 = S0(ay) + MAJ(ay, AA(p,1,nr-2), AA(p,1,nr-3));
                        u32 da_nx = (t1_1 + t2_1) - (t1_0 + t2_0);
                        if (da_nx != 0) continue;
                        if (nr == 20 && de_nx != dE20_req) continue;
                        if (nr == 21 && de_nx != 0) continue;
                        if (nr == 22 && de_nx != dE22_req) continue;
                        if (nr == 23 && de_nx != 0) continue;
                        // Note: for nr == 19, we DO NOT restrict de_nx at all! Wait: if de_nx is arbitrary, can row 23 still cancel it?
                        // We'll see! For Mode 1 let's check both unrestricted dE19 (mode==2) and dE19==0xfff80020 (mode==1)!
                        if (mode == 1 && nr == 19 && de_nx != 0xfff80020) continue;
                    }
                }
                St s = cur[idx];
                s.W[0][r] = wx; s.W[1][r] = wx;
                EE(&s,0,r) = ex; EE(&s,1,r) = ey;
                AA(&s,0,r) = ax; AA(&s,1,r) = ay;
                nx[got++] = s;
            }
            free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1); free(p_dsch);
            if (stalled) break;
            lv[r - 18] = log2((double)(N - 1) / (double)(tries - 1));
            St *tmp = cur; cur = nx; nx = tmp;
        }
        if (stalled) {
            printf("[%s] seed %d STALLED at r=%d\n", label, sd, stalled);
            continue;
        }
        // Final stage: rows 24..38 with random (w8 in F8, w9 in F9)
        int T_rep = 2048;
        uint64_t prop = (uint64_t)N * T_rep, succ = 0;
        for (uint64_t k = 0; k < prop; k++) {
            St s = cur[k % N];
            u32 w8 = pat8[nxt() % n_pat8] | (r32() & ~MASK8);
            u32 w9 = pat9[nxt() % n_pat9] | (r32() & ~MASK9);
            s.W[0][8] = w8; s.W[1][8] = w8 + D8;
            s.W[0][9] = w9; s.W[1][9] = w9 + D9;
            for (int r = 24; r < 39; r++) {
                sched_r(&s, r);
                step_r(&s, r);
            }
            int eq = 1;
            for (int i = 35; i < 39; i++) {
                if (AA(&s,0,i) != AA(&s,1,i) || EE(&s,0,i) != EE(&s,1,i)) { eq = 0; break; }
            }
            succ += eq;
        }
        lv[6] = succ ? log2((double)succ / prop) : -99.0;
        double tot = 0;
        for (int i = 0; i < 7; i++) { tot += lv[i]; stage_sum[i] += lv[i]; }
        sum_tail += exp2(tot);
        printf("[%s] sd=%d | r18=%.2f r19=%.2f r20=%.2f r21=%.2f r22=%.2f r23=%.2f r24..38=%.2f (hits=%llu/%llu) | tail18=%.3f\n",
               label, sd, lv[0], lv[1], lv[2], lv[3], lv[4], lv[5], lv[6],
               (unsigned long long)succ, (unsigned long long)prop, tot);
        fflush(stdout);
    }
    printf("==> [%s] MEAN (%d seeds): r18=%.2f r19=%.2f r20=%.2f r21=%.2f r22=%.2f r23=%.2f r24..38=%.2f | log2(mean tail18)=%.4f\n\n",
           label, n_seeds,
           stage_sum[0]/n_seeds, stage_sum[1]/n_seeds, stage_sum[2]/n_seeds,
           stage_sum[3]/n_seeds, stage_sum[4]/n_seeds, stage_sum[5]/n_seeds,
           stage_sum[6]/n_seeds, log2(sum_tail / n_seeds));
    free(cur); free(nx);
}

int main(void) {
    init_f89();
    printf("init_f89: n_pat8=%d, n_pat9=%d\n", n_pat8, n_pat9);

    // 1. r39tail.py spine (CV_V2, MX_V2, MY_V2)
    const u32 CV_V2[8] = {0xaa79ff87,0x65c5bb49,0xd0a84bfd,0x90ccc398,0xfac64fb6,0x4ff7998a,0xb1af5ec5,0xaa1ed4d5};
    const u32 MX_V2[16] = {0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
                           0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0};
    u32 MY_V2[16];
    for (int i = 0; i < 16; i++) MY_V2[i] = MX_V2[i] + DL[i];
    St st_v2 = build_start(CV_V2, MX_V2, MY_V2);
    printf("V2 start: W16=0x%08x W17=0x%08x dW16=0x%08x dW17=0x%08x\n",
           st_v2.W[0][16], st_v2.W[0][17], st_v2.W[1][16]-st_v2.W[0][16], st_v2.W[1][17]-st_v2.W[0][17]);

    // 2. T23.dat spine
    const u32 CV_T23[8] = {0xb21e3e63,0xd12deef2,0x71a28861,0x1c40a0d4, 0x15bb07fb,0xb326f54c,0x020b80dd,0x0e6446c1};
    const u32 MX_T23[16] = {0x5ee50e16,0xb5a4f02b,0xa58b289e,0xf713de5d,0x3b96d2db,0x215da7e2,0x3674669a,0x2ca65d8d,
                            0xa99c40e3,0x1fae8a20,0x42e88746,0x01003fbb,0xe8d6fe22,0xb06304c1,0x43660040,0x4891771f};
    u32 MY_T23[16];
    for (int i = 0; i < 16; i++) MY_T23[i] = MX_T23[i] + DL[i];
    // Note: in T23.dat, W[0][16] = 0xbca1c321, W[0][17] = 0x71e9ba98? Let's check!
    St st_t23 = build_start(CV_T23, MX_T23, MY_T23);
    printf("T23 start: W16=0x%08x W17=0x%08x (forcing W16=0xbca1c321, W17=0x71e9ba98)\n",
           st_t23.W[0][16], st_t23.W[0][17]);
    // Override W[0][16], W[0][17] cleanly (and recompute steps 16, 17):
    u32 dw16 = st_t23.W[1][16] - st_t23.W[0][16];
    u32 dw17 = st_t23.W[1][17] - st_t23.W[0][17];
    st_t23.W[0][16] = 0xbca1c321; st_t23.W[1][16] = 0xbca1c321 + dw16;
    step_r(&st_t23, 16);
    st_t23.W[0][17] = 0x71e9ba98; st_t23.W[1][17] = 0x71e9ba98 + dw17;
    step_r(&st_t23, 17);

    run_smc("V2-r39tail-exact", st_v2, 0, 1024, 4);
    run_smc("T23-r39tail-exact", st_t23, 0, 1024, 4);
    run_smc("V2-modular-only-fixedE19", st_v2, 1, 1024, 4);
    run_smc("V2-modular-only-freeE19", st_v2, 2, 1024, 4);
    return 0;
}
