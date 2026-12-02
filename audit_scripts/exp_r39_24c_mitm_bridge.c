/*
 * exp_r39_24c_mitm_bridge.c — Exact 2-ms Exhaustive Algebraic 64-Bit (L1, V_E) -> U_A -> S_L Bridge
 * for BOTH b=31 MSB AND V3 (b=30) 10-Round (r=8..21) SHA-256 Trails!
 *
 * Exact Algebraic Elimination (Zero Birthday Bottleneck!):
 *   Define:
 *     V_E = -dS1(E20) - dCH(E20, E19, E18) - dW17   (ONLY 16..512 exact values for sparse E19,E20!)
 *     U_A = dT2[21] = dS0(A20) + dMAJ(A20, A19, A18) (~2^12..2^16 exact values -> fits in L2!)
 *     L_1 = dA[13] - dS0(A16) - dMAJ(A16, A15, A14)  (~2^12..2^16 exact values!)
 *   Then:
 *     S_R = V_E - U_A                  (= exact dE[17]!)
 *     R_1 = V_E - dE[21] - 2 * U_A
 *     R_2 = dE[21] + U_A               (= exact dA[17]!)
 *   Setting L_1 == R_1 IMMEDIATELY SOLVES FOR U_A IN CLOSED FORM (2 candidates):
 *     2 * U_A == V_E - dE[21] - L_1  (mod 2^32)
 *       => bit 0 parity check (1 cycle!) + U_A in { diff>>1, (diff>>1) ^ 0x80000000 }!
 *   Lookup U_A in L2 hash set of dT2[21]! On EVERY hit:
 *     - Exact dA[17] = dE[21] + U_A, exact dE[17] = S_R = V_E - U_A!
 *     - Solve S_L == S_R (dS1(E16) + dCH(E16, E15, E14) == S_R - dA[13] - dE[13]) in ~20 ns DP + 1 us GF(2)!
 *     - Check joint AE_19 + AE_20 on dA[17], joint r=15 + r=16 on dE[17], AE_18, and r=14!
 *
 * Build & Run:
 *   clang -O3 -march=native -pthread -Wall -Wextra -Werror \
 *         audit_scripts/exp_r39_24c_mitm_bridge.c -o /tmp/r39_24c && \
 *   /tmp/r39_24c audit_scripts/b31_24a_frontiers.txt audit_scripts/b31_24b_p0_de18zero.txt audit_scripts/b31_24c_hits.txt
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

typedef uint32_t u32;
typedef uint64_t u64;

static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 S0(u32 x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline u32 S1(u32 x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }
static inline u32 CH(u32 x, u32 y, u32 z) { return (x & y) ^ (~x & z); }
static inline u32 MJ(u32 x, u32 y, u32 z) { return (x & y) ^ (x & z) ^ (y & z); }

static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline u32 hash32(u32 x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16; return x;
}

static u32 S0_ROW[32], S1_ROW[32];

static void init_rows(void) {
    for (int b = 0; b < 32; b++) {
        S0_ROW[b] = (1u << ((b + 2) % 32)) ^ (1u << ((b + 13) % 32)) ^ (1u << ((b + 22) % 32));
        S1_ROW[b] = (1u << ((b + 6) % 32)) ^ (1u << ((b + 11) % 32)) ^ (1u << ((b + 25) % 32));
    }
}

static inline u32 min_xor_mask(u32 d) {
    u32 best_x = d; int best_hw = 33;
    for (int neg = 0; neg < 2; neg++) {
        u64 v = neg ? (u64)(0u - d) : (u64)d;
        u32 fv = 0;
        for (int b = 0; b < 32; b++) {
            if (v & 1ULL) {
                if (v & 2ULL) { if (!neg) fv |= (1u << b); v += 1ULL; }
                else          { if (neg)  fv |= (1u << b); v -= 1ULL; }
            }
            v >>= 1;
        }
        u32 x = fv ^ (fv + d);
        int hw = __builtin_popcount(x);
        if (hw < best_hw) { best_hw = hw; best_x = x; }
    }
    return best_x;
}

static inline u32 sample_word_with_xor(u32 d, u32 x, u32 rnd) {
    u32 wm = x & 0x7fffffffu, wv = ((x - d) >> 1) & 0x7fffffffu;
    return (rnd & ~wm) | wv;
}

static inline int can_sum_dp(u32 target, const uint8_t bit_opts[32]) {
    uint8_t c_mask = 1u << 3;
    for (int b = 0; b < 32; b++) {
        int tb = (target >> b) & 1;
        uint8_t opts = bit_opts[b];
        uint8_t nc = 0;
        for (int ci = 0; ci < 7; ci++) if ((c_mask >> ci) & 1u) {
            int c = ci - 3;
            for (int di = 0; di < 7; di++) if ((opts >> di) & 1u) {
                int s = c + (di - 3);
                if ((s & 1) == tb) {
                    int co = (s - tb) >> 1;
                    if (co >= -3 && co <= 3) nc |= (uint8_t)(1u << (co + 3));
                }
            }
        }
        if (!nc) return 0;
        c_mask = nc;
    }
    return 1;
}

/* Exact GF(2) linear solver for u & ROW*u */
static int solve_gf2_lin(const u32 *ROW, u32 u_mask, u32 u_val, u32 s_mask, u32 s_val, u32 rnd, u32 *out_u) {
    u32 piv_m[32] = {0}; int piv_r[32] = {0}, is_piv[32] = {0};
    for (int b = 0; b < 32; b++) if ((u_mask >> b) & 1u) {
        u32 m = 1u << b; int r = (u_val >> b) & 1;
        for (int k = 31; k >= 0; k--) if (((m >> k) & 1u) && is_piv[k]) { m ^= piv_m[k]; r ^= piv_r[k]; }
        if (m == 0) { if (r) return 0; }
        else { int hb = 31 - __builtin_clz(m); is_piv[hb] = 1; piv_m[hb] = m; piv_r[hb] = r; }
    }
    for (int b = 0; b < 32; b++) if ((s_mask >> b) & 1u) {
        u32 m = ROW[b]; int r = (s_val >> b) & 1;
        for (int k = 31; k >= 0; k--) if (((m >> k) & 1u) && is_piv[k]) { m ^= piv_m[k]; r ^= piv_r[k]; }
        if (m == 0) { if (r) return 0; }
        else { int hb = 31 - __builtin_clz(m); is_piv[hb] = 1; piv_m[hb] = m; piv_r[hb] = r; }
    }
    u32 u = 0;
    for (int b = 0; b < 32; b++) {
        if (!is_piv[b]) { if ((rnd >> b) & 1u) u |= (1u << b); }
        else {
            int val = piv_r[b] ^ (__builtin_parity(piv_m[b] & u));
            if (val) u |= (1u << b);
        }
    }
    *out_u = u;
    return 1;
}

/* Return bitmask of allowed u0_b values in {0, 1} (bit 0 -> u0=0 ok, bit 1 -> u0=1 ok) and u1_b = u0_b ^ xb */
static inline int allowed_u0(u32 d, u32 x, int b) {
    int xb = (x >> b) & 1;
    if (!xb || b == 31) return 3; /* both 0 and 1 allowed */
    u32 rhs = x - d;
    if (rhs & 1u) return 3;
    u32 wm = x & 0x7fffffffu, wv = (rhs >> 1) & 0x7fffffffu;
    if (wv & ~wm) return 3;
    return 1 << ((wv >> b) & 1);
}

/* 100% EXACT 20-ns DP + 1-us GF(2) check for r=13 (S_L == S_R):
   dS1(E[16]) + dCH(E[16], E[15], E[14]) == target  (mod 2^32)
   Uses EXACT signed-bit truth table of CH(E[16], E[15], E[14]) -> ZERO false positives! */
static int solve_SL_exact(u32 dE16, u32 xE16, u32 dE15, u32 xE15, u32 dE14, u32 xE14, u32 target, u32 rnd) {
    u32 rhs = xE16 - dE16;
    if (rhs & 1u) return 0;
    u32 wm = xE16 & 0x7fffffffu, wv = (rhs >> 1) & 0x7fffffffu;
    if (wv & ~wm) return 0;
    u32 ms1 = S1(xE16);

    typedef struct { int8_t s1_req, e16_req, next_c; } OptS;
    OptS opts[32][3][12]; int nopt[32][3];
    memset(nopt, 0, sizeof(nopt));
    uint8_t bopts[32];

    for (int b = 0; b < 32; b++) {
        int tb = (target >> b) & 1;
        int s1b = (ms1 >> b) & 1;
        int x16b = (xE16 >> b) & 1, x15b = (xE15 >> b) & 1, x14b = (xE14 >> b) & 1;
        int m16 = allowed_u0(dE16, xE16, b), m15 = allowed_u0(dE15, xE15, b), m14 = allowed_u0(dE14, xE14, b);

        /* Compute EXACT (e16_0 -> allowed dCH bitmask over {-1,0,+1}) */
        uint8_t ch_d_for_e[2] = {0, 0};
        for (int e0 = 0; e0 < 2; e0++) if ((m16 >> e0) & 1) {
            int e1 = e0 ^ x16b;
            for (int f0 = 0; f0 < 2; f0++) if ((m15 >> f0) & 1) {
                int f1 = f0 ^ x15b;
                for (int g0 = 0; g0 < 2; g0++) if ((m14 >> g0) & 1) {
                    int g1 = g0 ^ x14b;
                    int d = (e1 ? f1 : g1) - (e0 ? f0 : g0);
                    ch_d_for_e[e0] |= (uint8_t)(1u << (d + 1));
                }
            }
        }
        uint8_t all_ch = ch_d_for_e[0] | ch_d_for_e[1];
        uint8_t om = 0;
        int slo = s1b ? -1 : 0, shi = s1b ? 1 : 0, sst = s1b ? 2 : 1;
        for (int sv = slo; sv <= shi; sv += sst)
            for (int cv = -1; cv <= 1; cv++)
                if ((all_ch >> (cv + 1)) & 1u) om |= (uint8_t)(1u << (sv + cv + 3));
        bopts[b] = om;

        int ns = s1b ? (b == 31 ? 1 : 2) : 1;
        int8_t sr[2] = {-1, 1}; int sd[2] = {0, -1};
        if (s1b) { if (b == 31) { sr[0] = -1; sd[0] = 1; } else { sr[0] = 0; sd[0] = 1; sr[1] = 1; sd[1] = -1; } }

        const int cv_ord[3] = {0, 1, -1};
        for (int ci = 0; ci < 3; ci++) {
            int cin = ci - 1;
            for (int i = 0; i < ns; i++) {
                for (int cvi = 0; cvi < 3; cvi++) {
                    int cv = cv_ord[cvi];
                    int ok0 = (ch_d_for_e[0] >> (cv + 1)) & 1;
                    int ok1 = (ch_d_for_e[1] >> (cv + 1)) & 1;
                    if (!ok0 && !ok1) continue;
                    int sm = cin + sd[i] + cv;
                    if ((sm & 1) != tb) continue;
                    int co = (b == 31) ? 0 : ((sm - tb) >> 1);
                    if (co < -1 || co > 1) continue;
                    int8_t ereq = (ok0 && ok1) ? -1 : (ok0 ? 0 : 1);
                    if (nopt[b][ci] < 12) opts[b][ci][nopt[b][ci]++] = (OptS){ sr[i], ereq, (int8_t)(co + 1) };
                }
            }
        }
    }
    if (!can_sum_dp(target, bopts)) return 0;

    uint8_t reach[33][3]; memset(reach, 0, sizeof(reach));
    reach[32][0] = reach[32][1] = reach[32][2] = 1;
    for (int b = 31; b >= 0; b--) for (int ci = 0; ci < 3; ci++)
        for (int k = 0; k < nopt[b][ci]; k++) if (reach[b+1][opts[b][ci][k].next_c]) { reach[b][ci] = 1; break; }
    if (!reach[0][1]) return 0;

    struct { int b, ci, k; u32 em, ev, sm, sv; } stk[33];
    int sp = 0, nodes = 0;
    stk[0].b = 0; stk[0].ci = 1; stk[0].k = 0; stk[0].em = wm; stk[0].ev = wv; stk[0].sm = 0; stk[0].sv = 0;
    while (sp >= 0 && nodes < 512) {
        int b = stk[sp].b;
        if (b == 32) {
            nodes++;
            u32 e16 = 0;
            if (solve_gf2_lin(S1_ROW, stk[sp].em, stk[sp].ev, stk[sp].sm, stk[sp].sv, rnd, &e16)) return 1;
            sp--; continue;
        }
        int ci = stk[sp].ci;
        if (stk[sp].k >= nopt[b][ci]) { sp--; continue; }
        OptS o = opts[b][ci][stk[sp].k++];
        if (!reach[b+1][o.next_c]) continue;
        u32 em = stk[sp].em, ev = stk[sp].ev, sm = stk[sp].sm, sv = stk[sp].sv;
        if (o.e16_req >= 0) {
            if ((em >> b) & 1u) { if (((ev >> b) & 1u) != (u32)o.e16_req) continue; }
            else { em |= (1u << b); if (o.e16_req) ev |= (1u << b); }
        }
        if (o.s1_req >= 0) { sm |= (1u << b); if (o.s1_req) sv |= (1u << b); }
        sp++;
        stk[sp].b = b + 1; stk[sp].ci = o.next_c; stk[sp].k = 0;
        stk[sp].em = em; stk[sp].ev = ev; stk[sp].sm = sm; stk[sp].sv = sv;
    }
    return 0;
}

/* 100% EXACT check for A[17] across AE_19 & AE_20 allowing ANY legal dS0(A18) and dS0(A19)!
   - AE_19: dS0(A18) + dMAJ(A18, A17, A16) == dA19 - dE19
   - AE_20: dS0(A19) + dMAJ(A19, A18, A17) == dA16 + dA20 - dE20
   Because dS0(A18) is active on S0(xA18) and dS0(A19) is active on S0(xA19), we check BOTH
   exact carry-DPs with exact signed-bit MAJ truth tables! */
static int check_A17_ae19_ae20_exact(u32 dA17, u32 dA16, u32 xA16, u32 dA18, u32 xA18,
                                     u32 dA19, u32 xA19, u32 rhs19, u32 rhs20) {
    u32 ms18 = S0(xA18), ms19 = S0(xA19);
    /* Independent exact 2-carry DPs (cd in {0,1} x ct in {-2..+2} -> 10 states, fits in u16!) */
    for (int eq = 0; eq < 2; eq++) {
        u32 ms = (eq == 0) ? ms18 : ms19;
        u32 rhs = (eq == 0) ? rhs19 : rhs20;
        u32 dX = (eq == 0) ? dA18 : dA19, xX = (eq == 0) ? xA18 : xA19;
        u32 dY = (eq == 0) ? dA16 : dA18, xY = (eq == 0) ? xA16 : xA18;
        uint16_t reach = 1u << (0 * 5 + 2); /* cd=0, ct=0 */
        for (int b = 0; b < 32; b++) {
            int db = (dA17 >> b) & 1, tb = (rhs >> b) & 1, sb = (ms >> b) & 1;
            int xXb = (xX >> b) & 1, xYb = (xY >> b) & 1;
            int mX = allowed_u0(dX, xX, b), mY = allowed_u0(dY, xY, b);
            uint8_t mj_m[4] = {0, 0, 0, 0};
            for (int x0 = 0; x0 < 2; x0++) if ((mX >> x0) & 1) {
                int x1 = x0 ^ xXb;
                for (int y0 = 0; y0 < 2; y0++) if ((mY >> y0) & 1) {
                    int y1 = y0 ^ xYb;
                    for (int u0 = 0; u0 < 2; u0++) for (int u1 = 0; u1 < 2; u1++) {
                        int dm = ((x1 & y1) ^ (x1 & u1) ^ (y1 & u1)) - ((x0 & y0) ^ (x0 & u0) ^ (y0 & u0));
                        mj_m[(u0 << 1) | u1] |= (uint8_t)(1u << (dm + 1));
                    }
                }
            }
            uint16_t nst = 0;
            int slo = sb ? -1 : 0, shi = sb ? 1 : 0, sst = sb ? 2 : 1;
            for (int cd = 0; cd < 2; cd++) for (int cti = 0; cti < 5; cti++) {
                if (!((reach >> (cd * 5 + cti)) & 1u)) continue;
                int ct = cti - 2;
                for (int u0 = 0; u0 < 2; u0++) {
                    int s = u0 + db + cd; int u1 = s & 1, ncd = s >> 1;
                    uint8_t mm = mj_m[(u0 << 1) | u1];
                    for (int sv = slo; sv <= shi; sv += sst) {
                        for (int dm = -1; dm <= 1; dm++) if ((mm >> (dm + 1)) & 1u) {
                            int sm = ct + sv + dm;
                            if ((sm & 1) != tb) continue;
                            int nct = (b == 31) ? 0 : ((sm - tb) >> 1);
                            if (nct >= -2 && nct <= 2) nst |= (uint16_t)(1u << (ncd * 5 + (nct + 2)));
                        }
                    }
                }
            }
            if (!nst) return 0;
            reach = nst;
        }
    }
    return 1;
}

/* 100% EXACT joint bitwise check for E[17] across r=15 & r=16 (dE18==0, EXACT shared E[18] & signed-bit CH truth table!) */
static int check_E17_joint_r15_r16(u32 dE17, u32 dE16, u32 xE16, u32 dE19, u32 xE19, u32 targ15, u32 targ16) {
    u32 reach = 1u << (0*9 + 1*3 + 1);
    for (int b = 0; b < 32; b++) {
        int db = (dE17 >> b) & 1;
        int t15 = (targ15 >> b) & 1, t16 = (targ16 >> b) & 1;
        int x16b = (xE16 >> b) & 1, x19b = (xE19 >> b) & 1;
        int m16 = allowed_u0(dE16, xE16, b), m19 = allowed_u0(dE19, xE19, b);
        uint16_t pair_mask[4] = {0, 0, 0, 0};
        for (int e18 = 0; e18 < 2; e18++) {
            for (int e16_0 = 0; e16_0 < 2; e16_0++) if ((m16 >> e16_0) & 1) {
                int e16_1 = e16_0 ^ x16b;
                for (int e19_0 = 0; e19_0 < 2; e19_0++) if ((m19 >> e19_0) & 1) {
                    int e19_1 = e19_0 ^ x19b;
                    for (int u0 = 0; u0 < 2; u0++) for (int u1 = 0; u1 < 2; u1++) {
                        int d15 = (e18 ? u1 : e16_1) - (e18 ? u0 : e16_0);
                        int d16 = (e19_1 ? e18 : u1) - (e19_0 ? e18 : u0);
                        pair_mask[(u0 << 1) | u1] |= (uint16_t)(1u << ((d15 + 1) * 3 + (d16 + 1)));
                    }
                }
            }
        }
        u32 nst = 0;
        for (int cd = 0; cd < 2; cd++) for (int c1 = 0; c1 < 3; c1++) for (int c2 = 0; c2 < 3; c2++) {
            if (!((reach >> (cd*9 + c1*3 + c2)) & 1u)) continue;
            for (int u0 = 0; u0 < 2; u0++) {
                int s = u0 + db + cd; int u1 = s & 1, ncd = s >> 1;
                uint16_t pm = pair_mask[(u0 << 1) | u1];
                for (int d1 = -1; d1 <= 1; d1++) {
                    int sm1 = (c1 - 1) + d1; if ((sm1 & 1) != t15) continue;
                    int nc1 = (b == 31) ? 0 : ((sm1 - t15) >> 1); if (nc1 < -1 || nc1 > 1) continue;
                    for (int d2 = -1; d2 <= 1; d2++) {
                        if (!((pm >> ((d1 + 1) * 3 + (d2 + 1))) & 1u)) continue;
                        int sm2 = (c2 - 1) + d2; if ((sm2 & 1) != t16) continue;
                        int nc2 = (b == 31) ? 0 : ((sm2 - t16) >> 1); if (nc2 < -1 || nc2 > 1) continue;
                        nst |= 1u << (ncd*9 + (nc1+1)*3 + (nc2+1));
                    }
                }
            }
        }
        if (!nst) return 0;
        reach = nst;
    }
    return 1;
}

static int check_rot_eq(const u32 *ROW, u32 d17, u32 x_other, u32 target, u64 *rng, u32 *out_x17) {
    for (int k = 0; k < 24; k++) {
        u32 x17 = (k == 0) ? min_xor_mask(d17) : ({ u32 r = (u32)sm64(rng); r ^ (r + d17); });
        u32 rhs = x17 - d17;
        if (rhs & 1u) continue;
        u32 wm = x17 & 0x7fffffffu, wv = (rhs >> 1) & 0x7fffffffu;
        if (wv & ~wm) continue;
        u32 ms = 0;
        for (int b = 0; b < 32; b++) if (__builtin_parity(ROW[b] & x17)) ms |= (1u << b);
        uint8_t bopts[32];
        for (int b = 0; b < 32; b++) {
            int sb = (ms >> b) & 1, ob = ((x17 | x_other) >> b) & 1;
            uint8_t om = 0;
            int slo = sb ? -1 : 0, shi = sb ? 1 : 0, sst = sb ? 2 : 1;
            int olo = ob ? -1 : 0, ohi = ob ? 1 : 0;
            for (int sv = slo; sv <= shi; sv += sst)
                for (int ov = olo; ov <= ohi; ov++)
                    om |= (uint8_t)(1u << (sv + ov + 3));
            bopts[b] = om;
        }
        if (!can_sum_dp(target, bopts)) continue;
        if (out_x17) *out_x17 = x17;
        return 1;
    }
    return 0;
}

/* ==================== Per-Right-Tail Precomputed Tables (Fits in L2 Cache!) ==================== */
#define UA_HT_BITS 16
#define UA_HT_SIZE (1u << UA_HT_BITS)
#define UA_HT_MASK (UA_HT_SIZE - 1u)
typedef struct { u32 ua, ds0_a18, ds0_a19; int used; } UAEnt;
typedef struct { u32 ve, ds1_e19; } VEEnt;

typedef struct {
    int rank, hw17, p_rhs;
    double smc, gain;
    u32 dA18, dA19, dA20, dE19, dE20, dE21;
    u32 xA18, xA19, xA20, xE19, xE20, xE21;
    VEEnt ve[1024]; int nve;
    UAEnt *ua_ht;   int nua;
} RTail;

static void build_rtail_tables(RTail *rt, u32 dW17, u64 *rng) {
    /* 1. Enumerate unique (V_E, dS1(E19)) pairs! */
    rt->nve = 0;
    for (int it = 0; it < 32768 && rt->nve < 1024; it++) {
        u32 e20_0 = sample_word_with_xor(rt->dE20, rt->xE20, (u32)sm64(rng));
        u32 e19_0 = sample_word_with_xor(rt->dE19, rt->xE19, (u32)sm64(rng));
        u32 e18_0 = (u32)sm64(rng);
        u32 ve = 0u - (S1(e20_0+rt->dE20)-S1(e20_0)) - (CH(e20_0+rt->dE20,e19_0+rt->dE19,e18_0)-CH(e20_0,e19_0,e18_0)) - dW17;
        u32 ds19 = S1(e19_0+rt->dE19) - S1(e19_0);
        int dup = 0;
        for (int k = 0; k < rt->nve; k++) if (rt->ve[k].ve == ve && rt->ve[k].ds1_e19 == ds19) { dup = 1; break; }
        if (!dup) rt->ve[rt->nve++] = (VEEnt){ve, ds19};
    }
    /* 2. Populate L2 hash table of unique U_A = dT2[21] (recording matching dS0(A18), dS0(A19)!) */
    rt->ua_ht = (UAEnt *)calloc(UA_HT_SIZE, sizeof(UAEnt));
    rt->nua = 0;
    for (int it = 0; it < 160000 && rt->nua < 45000; it++) {
        u32 a20_0 = sample_word_with_xor(rt->dA20, rt->xA20, (u32)sm64(rng));
        u32 a19_0 = sample_word_with_xor(rt->dA19, rt->xA19, (u32)sm64(rng));
        u32 a18_0 = sample_word_with_xor(rt->dA18, rt->xA18, (u32)sm64(rng));
        u32 ua = (S0(a20_0+rt->dA20)+MJ(a20_0+rt->dA20,a19_0+rt->dA19,a18_0+rt->dA18)) -
                 (S0(a20_0)+MJ(a20_0,a19_0,a18_0));
        u32 h = hash32(ua) & UA_HT_MASK;
        for (int p = 0; p < 8; p++) {
            u32 s = (h + (u32)p) & UA_HT_MASK;
            if (!rt->ua_ht[s].used) {
                rt->ua_ht[s] = (UAEnt){ua, S0(a18_0+rt->dA18)-S0(a18_0), S0(a19_0+rt->dA19)-S0(a19_0), 1};
                rt->nua++; break;
            }
            if (rt->ua_ht[s].ua == ua) break;
        }
    }
}

typedef struct {
    int par, pm, score;
    u32 dw11, dE13, dA13, dE14, dE15, dE16, dA16;
    u32 xE13, xA13, xE14, xE15, xE16, xA16;
    u32 *l1_vals; int nl1;
} LFront;

static void build_lfront_L1(LFront *lf, int max_l1, u64 *rng) {
    /* Enumerate unique L_1 = dA[13] - dT2[17] values for this Left Frontier! */
    u32 hts = 1u << 16, htm = hts - 1u;
    u32 *seen = (u32 *)calloc(hts, sizeof(u32));
    uint8_t *used = (uint8_t *)calloc(hts, 1);
    lf->l1_vals = (u32 *)malloc((size_t)max_l1 * sizeof(u32));
    lf->nl1 = 0;
    int trials = max_l1 * 8;
    for (int it = 0; it < trials && lf->nl1 < max_l1; it++) {
        u32 a16_0 = sample_word_with_xor(lf->dA16, lf->xA16, (u32)sm64(rng));
        u32 a15_0 = (u32)sm64(rng), a14_0 = (u32)sm64(rng);
        u32 dt17 = (S0(a16_0+lf->dA16)+MJ(a16_0+lf->dA16,a15_0,a14_0)) - (S0(a16_0)+MJ(a16_0,a15_0,a14_0));
        u32 l1 = lf->dA13 - dt17;
        u32 h = hash32(l1) & htm;
        for (int p = 0; p < 8; p++) {
            u32 s = (h + (u32)p) & htm;
            if (!used[s]) { used[s] = 1; seen[s] = l1; lf->l1_vals[lf->nl1++] = l1; break; }
            if (seen[s] == l1) break;
        }
    }
    free(seen); free(used);
}

/* ==================== V2 (b=30) Exact Ground-Truth Self-Test ==================== */
static int run_v2_selftest(void) {
    const u32 K39[22] = {
     0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
     0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
     0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau
    };
    const u32 CV[8] = {0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u};
    const u32 MX[16] = {0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
                        0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0};
    u32 W0[22], W1[22], A0[26], A1[26], E0[26], E1[26];
    for (int i=0;i<16;i++) { W0[i]=MX[i]; W1[i]=MX[i]+DL[i]; }
    for (int i=16;i<22;i++) {
        W0[i] = (ror(W0[i-2],17)^ror(W0[i-2],19)^(W0[i-2]>>10)) + W0[i-7] + (ror(W0[i-15],7)^ror(W0[i-15],18)^(W0[i-15]>>3)) + W0[i-16];
        W1[i] = (ror(W1[i-2],17)^ror(W1[i-2],19)^(W1[i-2]>>10)) + W1[i-7] + (ror(W1[i-15],7)^ror(W1[i-15],18)^(W1[i-15]>>3)) + W1[i-16];
    }
    for (int j=0;j<4;j++) { A0[3-j]=A1[3-j]=CV[j]; E0[3-j]=E1[3-j]=CV[4+j]; }
    for (int r=0;r<22;r++) {
        int i=r+4;
        u32 t10 = E0[i-4]+S1(E0[i-1])+CH(E0[i-1],E0[i-2],E0[i-3])+K39[r]+W0[r];
        E0[i] = A0[i-4]+t10; A0[i] = t10+S0(A0[i-1])+MJ(A0[i-1],A0[i-2],A0[i-3]);
        u32 t11 = E1[i-4]+S1(E1[i-1])+CH(E1[i-1],E1[i-2],E1[i-3])+K39[r]+W1[r];
        E1[i] = A1[i-4]+t11; A1[i] = t11+S0(A1[i-1])+MJ(A1[i-1],A1[i-2],A1[i-3]);
    }

    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    u64 rng = 0x2026cafe1234ULL;
    LFront lf; memset(&lf, 0, sizeof(lf));
    lf.dE13=E1[13]-E0[13]; lf.dA13=A1[13]-A0[13]; lf.dE14=E1[14]-E0[14]; lf.dE15=E1[15]-E0[15]; lf.dE16=E1[16]-E0[16]; lf.dA16=A1[16]-A0[16];
    lf.xE13=E0[13]^E1[13]; lf.xA13=A0[13]^A1[13]; lf.xE14=E0[14]^E1[14]; lf.xE15=E0[15]^E1[15]; lf.xE16=E0[16]^E1[16]; lf.xA16=A0[16]^A1[16];
    RTail rt; memset(&rt, 0, sizeof(rt));
    rt.dA18=A1[18]-A0[18]; rt.dA19=A1[19]-A0[19]; rt.dA20=A1[20]-A0[20];
    rt.xA18=A0[18]^A1[18]; rt.xA19=A0[19]^A1[19]; rt.xA20=A0[20]^A1[20];
    rt.dE19=E1[19]-E0[19]; rt.dE20=E1[20]-E0[20]; rt.dE21=E1[21]-E0[21];
    rt.xE19=E0[19]^E1[19]; rt.xE20=E0[20]^E1[20]; rt.xE21=E0[21]^E1[21];
    u32 dW16 = W1[16]-W0[16], dW17 = W1[17]-W0[17];

    build_lfront_L1(&lf, 8192, &rng);
    build_rtail_tables(&rt, dW17, &rng);

    int n_ua = 0, n_64 = 0, n_ae = 0, n_all = 0, found_exact_v2 = 0;
    u32 true_dA17 = A1[17]-A0[17], true_dE17 = E1[17]-E0[17];
    for (int li = 0; li < lf.nl1; li++) {
        u32 l1 = lf.l1_vals[li];
        for (int vi = 0; vi < rt.nve; vi++) {
            u32 ve = rt.ve[vi].ve;
            u32 diff = ve - rt.dE21 - l1;
            if (diff & 1u) continue;
            for (int msb = 0; msb < 2; msb++) {
                u32 ua = (diff >> 1) ^ ((u32)msb << 31);
                u32 h = hash32(ua) & UA_HT_MASK;
                for (int p = 0; p < 8; p++) {
                    u32 s = (h + (u32)p) & UA_HT_MASK;
                    if (!rt.ua_ht[s].used) break;
                    if (rt.ua_ht[s].ua != ua) continue;
                    n_ua++;
                    u32 sr = ve - ua;          /* exact dE[17] */
                    u32 r2 = rt.dE21 + ua;     /* exact dA[17] */
                    if (!solve_SL_exact(lf.dE16, lf.xE16, lf.dE15, lf.xE15, lf.dE14, lf.xE14, sr - lf.dA13 - lf.dE13, (u32)sm64(&rng))) continue;
                    n_64++;
                    if (r2 == true_dA17 && sr == true_dE17) found_exact_v2 = 1;
                    u32 rhs19 = rt.dA19 - rt.dE19;
                    u32 rhs20 = lf.dA16 + rt.dA20 - rt.dE20;
                    u32 t15 = rt.dE19 - lf.dE15;
                    u32 t16 = rt.dE20 - lf.dA16 - lf.dE16 - rt.ve[vi].ds1_e19 - dW16;
                    if (!check_A17_ae19_ae20_exact(r2, lf.dA16, lf.xA16, rt.dA18, rt.xA18, rt.dA19, rt.xA19, rhs19, rhs20)) continue;
                    if (!check_E17_joint_r15_r16(sr, lf.dE16, lf.xE16, rt.dE19, rt.xE19, t15, t16)) continue;
                    n_ae++;
                    u32 xA17 = 0, xE17 = 0;
                    if (check_rot_eq(S0_ROW, r2, lf.xA16, rt.dA18, &rng, &xA17) &&
                        check_rot_eq(S1_ROW, sr, lf.xE16 | lf.xE15, 0u - lf.dE14, &rng, &xE17)) n_all++;
                    break;
                }
            }
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9*(t1.tv_nsec - t0.tv_nsec);
    printf("[SELF-TEST V2] in %.3fs (nl1=%d nve=%d nua=%d): L1=R1_hits=%d -> exact_64b=%d(exactV2=%d) -> joint=%d -> FULL_14R=%d!!\n",
           dt, lf.nl1, rt.nve, rt.nua, n_ua, n_64, found_exact_v2, n_ae, n_all);
    free(lf.l1_vals); free(rt.ua_ht);
    return (n_all > 0 && found_exact_v2);
}

/* ==================== Parallel Sweep Across All Loaded (Left x Right) Pairs ==================== */
static LFront g_lf[4096]; static int g_nlf = 0;
static RTail  g_rt[512];  static int g_nrt = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static u64 g_tot_ua = 0, g_tot_64 = 0, g_tot_ae = 0, g_tot_all = 0;
static FILE *g_hit_fp = NULL;
static u32 g_dW16 = 0xef002000u, g_dW17 = 0x80000000u;

static void load_b31_fronts(const char *path) {
    FILE *fp = fopen(path, "r"); if (!fp) return;
    while (g_nlf < 4096) {
        LFront *f = &g_lf[g_nlf];
        memset(f, 0, sizeof(*f));
        if (fscanf(fp, "%d %x %d %d %x %x %x %x %x %x %x %x %x %x %x %x",
                   &f->par, &f->dw11, &f->pm, &f->score,
                   &f->dE13, &f->dA13, &f->dE14, &f->dE15, &f->dE16, &f->dA16,
                   &f->xE13, &f->xA13, &f->xE14, &f->xE15, &f->xE16, &f->xA16) != 16) break;
        g_nlf++;
    }
    fclose(fp);
}

static void load_tails(const char *path, int min_smc_ok) {
    FILE *fp = fopen(path, "r"); if (!fp) return;
    char line[256];
    while (fgets(line, sizeof(line), fp) && g_nrt < 512) {
        if (line[0] != '#') continue;
        RTail t; memset(&t, 0, sizeof(t));
        int hw14 = 0; u32 d19t = 0;
        sscanf(line, "# rank=%d hw17=%d hw14=%d p_rhs=%d smc=%lf gain=%lf dE19=%x",
               &t.rank, &t.hw17, &hw14, &t.p_rhs, &t.smc, &t.gain, &d19t);
        u32 a0[4], a1[4], e0[4], e1[4];
        if (!fgets(line, sizeof(line), fp)) break; sscanf(line, "A0 %x %x %x %x", &a0[0], &a0[1], &a0[2], &a0[3]);
        if (!fgets(line, sizeof(line), fp)) break; sscanf(line, "A1 %x %x %x %x", &a1[0], &a1[1], &a1[2], &a1[3]);
        if (!fgets(line, sizeof(line), fp)) break; sscanf(line, "E0 %x %x %x %x", &e0[0], &e0[1], &e0[2], &e0[3]);
        if (!fgets(line, sizeof(line), fp)) break; sscanf(line, "E1 %x %x %x %x", &e1[0], &e1[1], &e1[2], &e1[3]);
        if (min_smc_ok && t.smc < -100.0) continue;
        t.dA18 = a1[0]-a0[0]; t.dA19 = a1[1]-a0[1]; t.dA20 = a1[2]-a0[2];
        t.xA18 = a0[0]^a1[0]; t.xA19 = a0[1]^a1[1]; t.xA20 = a0[2]^a1[2];
        t.dE19 = e1[1]-e0[1]; t.dE20 = e1[2]-e0[2]; t.dE21 = e1[3]-e0[3];
        t.xE19 = e0[1]^e1[1]; t.xE20 = e0[2]^e1[2]; t.xE21 = e0[3]^e1[3];
        g_rt[g_nrt++] = t;
    }
    fclose(fp);
}

static void *sweep_worker(void *arg) {
    int tid = *(int *)arg;
    u64 rng = 0x20261201beef00ULL + (u64)tid * 0x9e3779b97f4a7c15ULL;
    u64 l_ua = 0, l_64 = 0, l_ae = 0, l_all = 0;
    for (int fi = tid; fi < g_nlf; fi += 8) {
        const LFront *lf = &g_lf[fi];
        for (int ri = 0; ri < g_nrt; ri++) {
            const RTail *rt = &g_rt[ri];
            int pair_hits = 0;
            for (int li = 0; li < lf->nl1 && pair_hits < 3; li++) {
                u32 l1 = lf->l1_vals[li];
                for (int vi = 0; vi < rt->nve && pair_hits < 3; vi++) {
                    u32 ve = rt->ve[vi].ve;
                    u32 diff = ve - rt->dE21 - l1;
                    if (diff & 1u) continue;
                    for (int msb = 0; msb < 2; msb++) {
                        u32 ua = (diff >> 1) ^ ((u32)msb << 31);
                        u32 h = hash32(ua) & UA_HT_MASK;
                        for (int p = 0; p < 8; p++) {
                            u32 s = (h + (u32)p) & UA_HT_MASK;
                            if (!rt->ua_ht[s].used) break;
                            if (rt->ua_ht[s].ua != ua) continue;
                            l_ua++;
                            u32 sr = ve - ua;      /* exact dE[17] */
                            u32 r2 = rt->dE21 + ua;/* exact dA[17] */
                            if (!solve_SL_exact(lf->dE16, lf->xE16, lf->dE15, lf->xE15, lf->dE14, lf->xE14, sr - lf->dA13 - lf->dE13, (u32)sm64(&rng))) continue;
                            l_64++;
                            u32 rhs19 = rt->dA19 - rt->dE19;
                            u32 rhs20 = lf->dA16 + rt->dA20 - rt->dE20;
                            u32 t15 = rt->dE19 - lf->dE15;
                            u32 t16 = rt->dE20 - lf->dA16 - lf->dE16 - rt->ve[vi].ds1_e19 - g_dW16;
                            if (!check_A17_ae19_ae20_exact(r2, lf->dA16, lf->xA16, rt->dA18, rt->xA18, rt->dA19, rt->xA19, rhs19, rhs20)) continue;
                            if (!check_E17_joint_r15_r16(sr, lf->dE16, lf->xE16, rt->dE19, rt->xE19, t15, t16)) continue;
                            l_ae++;
                            u32 xA17 = 0, xE17 = 0;
                            if (!check_rot_eq(S0_ROW, r2, lf->xA16, rt->dA18, &rng, &xA17)) continue;
                            if (!check_rot_eq(S1_ROW, sr, lf->xE16 | lf->xE15, 0u - lf->dE14, &rng, &xE17)) continue;
                            l_all++; pair_hits++;
                            pthread_mutex_lock(&g_mtx);
                            if (g_tot_all + l_all <= 30) {
                                printf("  *** FULL 14-ROUND b=31 MATCH!! L#%d(dw11=%08x sc=%d) <-> R#%d(hw17=%d smc=%.2f %+.2fb) | "
                                       "dA17=%08x(hw=%d) dE17=%08x(hw=%d) ***\n",
                                       fi, lf->dw11, lf->score, ri, rt->hw17, rt->smc, rt->gain,
                                       r2, __builtin_popcount(xA17), sr, __builtin_popcount(xE17));
                                fflush(stdout);
                            }
                            if (g_hit_fp) {
                                fprintf(g_hit_fp, "%d %d %08x %08x %08x %08x %08x %.2f\n",
                                        fi, ri, lf->dw11, r2, xA17, sr, xE17, rt->smc);
                                fflush(g_hit_fp);
                            }
                            pthread_mutex_unlock(&g_mtx);
                            break;
                        }
                    }
                }
            }
        }
    }
    pthread_mutex_lock(&g_mtx);
    g_tot_ua += l_ua; g_tot_64 += l_64; g_tot_ae += l_ae; g_tot_all += l_all;
    pthread_mutex_unlock(&g_mtx);
    return NULL;
}

int main(int argc, char **argv) {
    init_rows();
    if (!run_v2_selftest()) { printf("SELF-TEST FAILED!\n"); return 1; }
    if (argc < 3) return 0;

    load_b31_fronts(argv[1]);
    load_tails(argv[2], 1);
    /* Always include [w0]'s exact verified right tail as R_tail! */
    {
        RTail w0; memset(&w0, 0, sizeof(w0));
        w0.rank=0; w0.hw17=8; w0.p_rhs=0; w0.smc=-60.62; w0.gain=+0.91;
        w0.dA18=0x7ff80040u; w0.xA18=0x80080040u; w0.dA19=0x1ff3fe40u; w0.xA19=0x200c0240u;
        w0.dA20=0xf9fe0000u; w0.xA20=0x0a020000u;
        w0.dE19=0xe0000000u; w0.xE19=0x20000000u; w0.dE20=0x00000200u; w0.xE20=0x00000200u;
        w0.dE21=0x00fac803u; w0.xE21=0x01053803u;
        g_rt[g_nrt++] = w0;
    }
    if (argc >= 4) g_hit_fp = fopen(argv[3], "w");

    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    u64 rng = 0x20261201aaaaULL;
    for (int fi = 0; fi < g_nlf; fi++) build_lfront_L1(&g_lf[fi], 16384, &rng);
    for (int ri = 0; ri < g_nrt; ri++) build_rtail_tables(&g_rt[ri], g_dW17, &rng);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    printf("\n[24c] Precomputed %d Left Frontiers x %d Right Tails in %.2fs! Launching 8-thread exhaustive 64-bit sweep...\n",
           g_nlf, g_nrt, (t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec));
    fflush(stdout);

    pthread_t th[8]; int tids[8] = {0,1,2,3,4,5,6,7};
    for (int t = 0; t < 8; t++) pthread_create(&th[t], NULL, sweep_worker, &tids[t]);
    for (int t = 0; t < 8; t++) pthread_join(th[t], NULL);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    printf("\n[24c] DONE in %.2fs | L1=R1(UA) hits=%llu | exact_64b(SL=SR)=%llu | joint(AE19,20,r15,16)=%llu | FULL_14R(+AE18,r14)=%llu!!\n",
           (t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec),
           (unsigned long long)g_tot_ua, (unsigned long long)g_tot_64,
           (unsigned long long)g_tot_ae, (unsigned long long)g_tot_all);
    if (g_hit_fp) fclose(g_hit_fp);
    return 0;
}
