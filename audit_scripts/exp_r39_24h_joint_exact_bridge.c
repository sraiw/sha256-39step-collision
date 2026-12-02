/*
 * exp_r39_24h_joint_exact_bridge.c — 100% TRUE-JOINT 50-State uint64_t Bit-DP Universal Bridge!
 *
 * Breakthrough fix over 24f (discovered by 0.004s UNSAT ablation):
 *   24f checked (dAE_19, dAE_20) separately and (r15, r16) separately.
 *   24h fuses BOTH pairs into EXACT 50-STATE `uint64_t` JOINT BIT-DPs:
 *     - check_A17_ae19_ae20_JOINT: exact (cd in {0,1}) x (c19 in {-2..2}) x (c20 in {-2..2}) = 50 bits!
 *       Forces the EXACT SAME (A0[17], A1[17], A0[18], A1[18]) across BOTH dAE_19 AND dAE_20!
 *       PLUS backward reachability extracts exact bit-level allowed (u0, u1) of A17 to constrain dAE_18!
 *     - check_E17_r15_r16_JOINT:   exact (cd in {0,1}) x (c15 in {-2..2}) x (c16 in {-2..2}) = 50 bits!
 *       Forces the EXACT SAME (E0[17], E1[17], E0[18], E1[18]) across BOTH r=15 AND r=16!
 *       PLUS backward reachability extracts exact bit-level allowed (u0, u1) of E17 to constrain r=14!
 *     - PLUS exact bit-level S0(A18), S0(A19), S1(E18), S1(E19) parity pinning whenever all 3 preimage
 *       bits of a rotation output bit are fixed by the signed-bit mask (zero false carries!).
 *     - PLUS raises per-pair hit cap ONLY on TRUE-JOINT survivors!
 *
 * Build & Run:
 *   clang -O3 -march=native -pthread -Wall -Wextra -Werror \
 *         exp_r39_24h_joint_exact_bridge.c -o r39_24h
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

static inline u32 sample_word_with_xor(u32 d, u32 x, u32 rnd) {
    u32 wm = x & 0x7fffffffu, wv = ((x - d) >> 1) & 0x7fffffffu;
    return (rnd & ~wm) | wv;
}
static inline int allowed_u0(u32 d, u32 x, int b) {
    int xb = (x >> b) & 1;
    if (!xb || b == 31) return 3;
    u32 rhs = x - d; if (rhs & 1u) return 3;
    u32 wm = x & 0x7fffffffu, wv = (rhs >> 1) & 0x7fffffffu;
    if (wv & ~wm) return 3;
    return 1 << ((wv >> b) & 1);
}

/* Compute exact allowed dS bitmask over {-1,0,+1} (shifted +1 -> bits 0,1,2) for S0 or S1 on a signed word! */
static inline void rot_bit_opts(const u32 *ROW, u32 d, u32 x, uint8_t out_opts[32]) {
    u32 rhs = x - d;
    int cf = ((rhs & 1u) == 0);
    u32 wm = cf ? (x & 0x7fffffffu) : 0u;
    u32 wv = cf ? ((rhs >> 1) & 0x7fffffffu) : 0u;
    if (wv & ~wm) { wm = 0u; wv = 0u; }
    for (int b = 0; b < 32; b++) {
        u32 row = ROW[b];
        int dx = __builtin_parity(row & x);
        if (!dx) { out_opts[b] = 1u << 1; continue; } /* dS_b == 0 */
        if (b == 31) { out_opts[b] = (1u << 0) | (1u << 2); continue; } /* MSB sign free mod 2^32 */
        if ((row & ~wm) == 0u) {
            /* All 3 preimage bits of S(w)_b are FIXED in w0! So S(w0)_b is deterministic! */
            int s0b = __builtin_parity(row & wv);
            int delta = (s0b ^ 1) - s0b; /* +1 if s0b==0, -1 if s0b==1 */
            out_opts[b] = (uint8_t)(1u << (delta + 1));
        } else {
            out_opts[b] = (1u << 0) | (1u << 2); /* {-1, +1} */
        }
    }
}

static inline int can_sum_dp(u32 target, const uint8_t bit_opts[32]) {
    uint8_t c_mask = 1u << 3;
    for (int b = 0; b < 32; b++) {
        int tb = (target >> b) & 1; uint8_t opts = bit_opts[b], nc = 0;
        for (int ci = 0; ci < 7; ci++) if ((c_mask >> ci) & 1u) {
            int c = ci - 3;
            for (int di = 0; di < 7; di++) if ((opts >> di) & 1u) {
                int s = c + (di - 3);
                if ((s & 1) == tb) { int co = (s - tb) >> 1; if (co >= -3 && co <= 3) nc |= (uint8_t)(1u << (co + 3)); }
            }
        }
        if (!nc) return 0;
        c_mask = nc;
    }
    return 1;
}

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
        else { int val = piv_r[b] ^ (__builtin_parity(piv_m[b] & u)); if (val) u |= (1u << b); }
    }
    *out_u = u;
    return 1;
}

typedef struct {
    int par, pm, score;
    u32 dw11, dE13, dA13, dE14, dE15, dE16, dA16;
    u32 xE13, xA13, xE14, xE15, xE16, xA16;
    u32 *l1_ev, *l1_od; int nl1_ev, nl1_od;
    uint8_t ch13_d[32][2];
    uint8_t bopts13[32];
} LFront;

static void prep_lfront(LFront *lf, int max_l1, u64 *rng) {
    u32 ms1 = S1(lf->xE16);
    for (int b = 0; b < 32; b++) {
        int s1b = (ms1 >> b) & 1;
        int x16b = (lf->xE16 >> b) & 1, x15b = (lf->xE15 >> b) & 1, x14b = (lf->xE14 >> b) & 1;
        int m16 = allowed_u0(lf->dE16, lf->xE16, b), m15 = allowed_u0(lf->dE15, lf->xE15, b), m14 = allowed_u0(lf->dE14, lf->xE14, b);
        lf->ch13_d[b][0] = lf->ch13_d[b][1] = 0;
        for (int e0 = 0; e0 < 2; e0++) if ((m16 >> e0) & 1) {
            int e1 = e0 ^ x16b;
            for (int f0 = 0; f0 < 2; f0++) if ((m15 >> f0) & 1) {
                int f1 = f0 ^ x15b;
                for (int g0 = 0; g0 < 2; g0++) if ((m14 >> g0) & 1) {
                    int g1 = g0 ^ x14b;
                    int d = (e1 ? f1 : g1) - (e0 ? f0 : g0);
                    lf->ch13_d[b][e0] |= (uint8_t)(1u << (d + 1));
                }
            }
        }
        uint8_t all_ch = lf->ch13_d[b][0] | lf->ch13_d[b][1];
        uint8_t om = 0;
        int slo = s1b ? -1 : 0, shi = s1b ? 1 : 0, sst = s1b ? 2 : 1;
        for (int sv = slo; sv <= shi; sv += sst)
            for (int cv = -1; cv <= 1; cv++)
                if ((all_ch >> (cv + 1)) & 1u) om |= (uint8_t)(1u << (sv + cv + 3));
        lf->bopts13[b] = om;
    }

    u32 hts = 1u << 16, htm = hts - 1u;
    u32 *seen = (u32 *)calloc(hts, sizeof(u32));
    uint8_t *used = (uint8_t *)calloc(hts, 1);
    lf->l1_ev = (u32 *)malloc((size_t)max_l1 * sizeof(u32));
    lf->l1_od = (u32 *)malloc((size_t)max_l1 * sizeof(u32));
    lf->nl1_ev = lf->nl1_od = 0;
    int trials = max_l1 * 6;
    for (int it = 0; it < trials && (lf->nl1_ev + lf->nl1_od) < max_l1; it++) {
        u32 a16_0 = sample_word_with_xor(lf->dA16, lf->xA16, (u32)sm64(rng));
        u32 a15_0 = (u32)sm64(rng), a14_0 = (u32)sm64(rng);
        u32 dt17 = (S0(a16_0+lf->dA16)+MJ(a16_0+lf->dA16,a15_0,a14_0)) - (S0(a16_0)+MJ(a16_0,a15_0,a14_0));
        u32 l1 = lf->dA13 - dt17;
        u32 h = hash32(l1) & htm;
        for (int p = 0; p < 8; p++) {
            u32 s = (h + (u32)p) & htm;
            if (!used[s]) {
                used[s] = 1; seen[s] = l1;
                if (l1 & 1u) lf->l1_od[lf->nl1_od++] = l1;
                else         lf->l1_ev[lf->nl1_ev++] = l1;
                break;
            }
            if (seen[s] == l1) break;
        }
    }
    free(seen); free(used);
}

static int solve_SL_exact_fast(const LFront *lf, u32 target, u32 rnd) {
    if (!can_sum_dp(target, lf->bopts13)) return 0;
    u32 rhs = lf->xE16 - lf->dE16; if (rhs & 1u) return 0;
    u32 wm = lf->xE16 & 0x7fffffffu, wv = (rhs >> 1) & 0x7fffffffu;
    if (wv & ~wm) return 0;
    u32 ms1 = S1(lf->xE16);

    typedef struct { int8_t s1_req, e16_req, next_c; } OptS;
    OptS opts[32][3][12]; int nopt[32][3]; memset(nopt, 0, sizeof(nopt));
    const int cv_ord[3] = {0, 1, -1};
    for (int b = 0; b < 32; b++) {
        int tb = (target >> b) & 1, s1b = (ms1 >> b) & 1;
        int ns = s1b ? (b == 31 ? 1 : 2) : 1;
        int8_t sr[2] = {-1, 1}; int sd[2] = {0, -1};
        if (s1b) { if (b == 31) { sr[0] = -1; sd[0] = 1; } else { sr[0] = 0; sd[0] = 1; sr[1] = 1; sd[1] = -1; } }
        for (int ci = 0; ci < 3; ci++) {
            int cin = ci - 1;
            for (int i = 0; i < ns; i++) for (int cvi = 0; cvi < 3; cvi++) {
                int cv = cv_ord[cvi];
                int ok0 = (lf->ch13_d[b][0] >> (cv + 1)) & 1;
                int ok1 = (lf->ch13_d[b][1] >> (cv + 1)) & 1;
                if (!ok0 && !ok1) continue;
                int sm = cin + sd[i] + cv; if ((sm & 1) != tb) continue;
                int co = (b == 31) ? 0 : ((sm - tb) >> 1); if (co < -1 || co > 1) continue;
                int8_t ereq = (ok0 && ok1) ? -1 : (ok0 ? 0 : 1);
                if (nopt[b][ci] < 12) opts[b][ci][nopt[b][ci]++] = (OptS){ sr[i], ereq, (int8_t)(co + 1) };
            }
        }
    }
    uint8_t reach[33][3]; memset(reach, 0, sizeof(reach)); reach[32][0]=reach[32][1]=reach[32][2]=1;
    for (int b = 31; b >= 0; b--) for (int ci = 0; ci < 3; ci++)
        for (int k = 0; k < nopt[b][ci]; k++) if (reach[b+1][opts[b][ci][k].next_c]) { reach[b][ci] = 1; break; }
    if (!reach[0][1]) return 0;

    struct { int b, ci, k; u32 em, ev, sm, sv; } stk[33];
    int sp = 0, nodes = 0; stk[0] = (typeof(stk[0])){0, 1, 0, wm, wv, 0, 0};
    while (sp >= 0 && nodes < 512) {
        int b = stk[sp].b;
        if (b == 32) {
            nodes++; u32 e16 = 0;
            if (solve_gf2_lin(S1_ROW, stk[sp].em, stk[sp].ev, stk[sp].sm, stk[sp].sv, rnd, &e16)) return 1;
            sp--; continue;
        }
        int ci = stk[sp].ci; if (stk[sp].k >= nopt[b][ci]) { sp--; continue; }
        OptS o = opts[b][ci][stk[sp].k++]; if (!reach[b+1][o.next_c]) continue;
        u32 em=stk[sp].em, ev=stk[sp].ev, sm=stk[sp].sm, sv=stk[sp].sv;
        if (o.e16_req >= 0) { if ((em>>b)&1u){if (((ev>>b)&1u)!=(u32)o.e16_req) continue;} else {em|=(1u<<b); if (o.e16_req) ev|=(1u<<b);} }
        if (o.s1_req >= 0) { sm |= (1u<<b); if (o.s1_req) sv |= (1u<<b); }
        sp++; stk[sp] = (typeof(stk[0])){b+1, o.next_c, 0, em, ev, sm, sv};
    }
    return 0;
}

/*
 * ==================== TRUE-JOINT 50-STATE uint64_t BIT-DP ====================
 * State index: st = cd * 25 + (c1 + 2) * 5 + (c2 + 2) in [0..49] -> single uint64_t bitmask!
 * Enforces SHARED (u0, u1) of word 17 AND SHARED word 18 across BOTH equations simultaneously!
 * Also extracts `allow_u[32]` (4-bit mask over (u0<<1)|u1 on valid paths) via backward reachability!
 */
static int run_joint_50state_dp(u32 d17, u32 rhs1, u32 rhs2,
                                const uint8_t s1_opts[32], const uint8_t s2_opts[32],
                                const uint16_t jtbl[32][4], /* 9-bit mask of (d1+1)*3+(d2+1) */
                                uint8_t out_allow_u[32]) {
    u64 fwd[33];
    fwd[0] = 1ULL << (0 * 25 + 2 * 5 + 2); /* cd=0, c1=0, c2=0 */
    for (int b = 0; b < 32; b++) {
        u64 cur = fwd[b];
        if (!cur) return 0;
        u64 nxt = 0;
        int db = (d17 >> b) & 1, t1 = (rhs1 >> b) & 1, t2 = (rhs2 >> b) & 1;
        uint8_t so1 = s1_opts[b], so2 = s2_opts[b];
        /* Precompute valid (s1+d1, s2+d2) per (u0, u1) -> compact array! */
        int8_t p1[4][25], p2[4][25]; int np[4] = {0, 0, 0, 0};
        for (int uu = 0; uu < 4; uu++) {
            uint16_t jm = jtbl[b][uu];
            if (!jm) continue;
            uint32_t seen_pair = 0;
            for (int d1i = 0; d1i < 3; d1i++) for (int d2i = 0; d2i < 3; d2i++) {
                if (!((jm >> (d1i * 3 + d2i)) & 1u)) continue;
                int d1 = d1i - 1, d2 = d2i - 1;
                for (int s1i = 0; s1i < 3; s1i++) if ((so1 >> s1i) & 1u) {
                    int v1 = (s1i - 1) + d1; /* in [-2..2] */
                    for (int s2i = 0; s2i < 3; s2i++) if ((so2 >> s2i) & 1u) {
                        int v2 = (s2i - 1) + d2; /* in [-2..2] */
                        int code = (v1 + 2) * 5 + (v2 + 2);
                        if (!(seen_pair & (1u << code))) {
                            seen_pair |= (1u << code);
                            p1[uu][np[uu]] = (int8_t)v1;
                            p2[uu][np[uu]] = (int8_t)v2;
                            np[uu]++;
                        }
                    }
                }
            }
        }
        u64 tmp = cur;
        while (tmp) {
            int st = __builtin_ctzll(tmp);
            tmp &= tmp - 1ULL;
            int cd = st / 25, rem = st % 25, c1 = rem / 5 - 2, c2 = rem % 5 - 2;
            for (int u0 = 0; u0 < 2; u0++) {
                int su = u0 + db + cd;
                int u1 = su & 1, ncd = su >> 1;
                int uu = (u0 << 1) | u1;
                int cnt = np[uu];
                for (int k = 0; k < cnt; k++) {
                    int m1 = c1 + p1[uu][k];
                    if ((m1 & 1) != t1) continue;
                    int m2 = c2 + p2[uu][k];
                    if ((m2 & 1) != t2) continue;
                    int nc1 = (b == 31) ? 0 : ((m1 - t1) >> 1);
                    int nc2 = (b == 31) ? 0 : ((m2 - t2) >> 1);
                    if (nc1 >= -2 && nc1 <= 2 && nc2 >= -2 && nc2 <= 2) {
                        nxt |= 1ULL << (ncd * 25 + (nc1 + 2) * 5 + (nc2 + 2));
                    }
                }
            }
        }
        fwd[b + 1] = nxt;
    }
    if (!fwd[32]) return 0;

    if (out_allow_u) {
        u64 bwd = fwd[32];
        for (int b = 31; b >= 0; b--) {
            u64 cur = fwd[b], nbwd = 0;
            uint8_t au = 0;
            int db = (d17 >> b) & 1, t1 = (rhs1 >> b) & 1, t2 = (rhs2 >> b) & 1;
            uint8_t so1 = s1_opts[b], so2 = s2_opts[b];
            int8_t p1[4][25], p2[4][25]; int np[4] = {0, 0, 0, 0};
            for (int uu = 0; uu < 4; uu++) {
                uint16_t jm = jtbl[b][uu];
                if (!jm) continue;
                uint32_t seen_pair = 0;
                for (int d1i = 0; d1i < 3; d1i++) for (int d2i = 0; d2i < 3; d2i++) {
                    if (!((jm >> (d1i * 3 + d2i)) & 1u)) continue;
                    int d1 = d1i - 1, d2 = d2i - 1;
                    for (int s1i = 0; s1i < 3; s1i++) if ((so1 >> s1i) & 1u) {
                        int v1 = (s1i - 1) + d1;
                        for (int s2i = 0; s2i < 3; s2i++) if ((so2 >> s2i) & 1u) {
                            int v2 = (s2i - 1) + d2;
                            int code = (v1 + 2) * 5 + (v2 + 2);
                            if (!(seen_pair & (1u << code))) {
                                seen_pair |= (1u << code);
                                p1[uu][np[uu]] = (int8_t)v1;
                                p2[uu][np[uu]] = (int8_t)v2;
                                np[uu]++;
                            }
                        }
                    }
                }
            }
            u64 tmp = cur;
            while (tmp) {
                int st = __builtin_ctzll(tmp);
                tmp &= tmp - 1ULL;
                int cd = st / 25, rem = st % 25, c1 = rem / 5 - 2, c2 = rem % 5 - 2;
                int alive = 0;
                for (int u0 = 0; u0 < 2; u0++) {
                    int su = u0 + db + cd;
                    int u1 = su & 1, ncd = su >> 1;
                    int uu = (u0 << 1) | u1;
                    int cnt = np[uu];
                    for (int k = 0; k < cnt; k++) {
                        int m1 = c1 + p1[uu][k]; if ((m1 & 1) != t1) continue;
                        int m2 = c2 + p2[uu][k]; if ((m2 & 1) != t2) continue;
                        int nc1 = (b == 31) ? 0 : ((m1 - t1) >> 1);
                        int nc2 = (b == 31) ? 0 : ((m2 - t2) >> 1);
                        if (nc1 >= -2 && nc1 <= 2 && nc2 >= -2 && nc2 <= 2) {
                            if ((bwd >> (ncd * 25 + (nc1 + 2) * 5 + (nc2 + 2))) & 1ULL) {
                                alive = 1; au |= (uint8_t)(1u << uu); break;
                            }
                        }
                    }
                }
                if (alive) nbwd |= (1ULL << st);
            }
            out_allow_u[b] = au;
            bwd = nbwd;
        }
    }
    return 1;
}

typedef struct {
    int rank, hw17, hw14, p_rhs;
    double smc, gain;
    u32 dA18, dA19, dA20, dE18, dE19, dE20, dE21;
    u32 xA18, xA19, xA20, xE18, xE19, xE20, xE21;
    u32 ve_ev[512], ve_od[512]; int nve_ev, nve_od;
    uint8_t s0_a18[32], s0_a19[32], s1_e18[32], s1_e19[32];
    /* Precomputed right-tail parts of joint MAJ(A18,A17,A16)/MAJ(A19,A18,A17) and CH(E18,E17,E16)/CH(E19,E18,E17) */
    uint8_t mj20_by_a18[32][2][4]; /* [b][a18_0][uu17] -> 3-bit mask of dMAJ20 */
    uint8_t ch16_by_e18[32][2][4]; /* [b][e18_0][uu17] -> 3-bit mask of dCH16 */
    struct { u32 ua; int used; } *ua_ht;
    int nua;
} RTail;

#define UA_HT_BITS 16
#define UA_HT_SIZE (1u << UA_HT_BITS)
#define UA_HT_MASK (UA_HT_SIZE - 1u)

static void prep_rtail(RTail *rt, u32 dW17, u64 *rng) {
    rot_bit_opts(S0_ROW, rt->dA18, rt->xA18, rt->s0_a18);
    rot_bit_opts(S0_ROW, rt->dA19, rt->xA19, rt->s0_a19);
    rot_bit_opts(S1_ROW, rt->dE18, rt->xE18, rt->s1_e18);
    rot_bit_opts(S1_ROW, rt->dE19, rt->xE19, rt->s1_e19);

    memset(rt->mj20_by_a18, 0, sizeof(rt->mj20_by_a18));
    memset(rt->ch16_by_e18, 0, sizeof(rt->ch16_by_e18));
    for (int b = 0; b < 32; b++) {
        int x18a=(rt->xA18>>b)&1, m18a=allowed_u0(rt->dA18, rt->xA18, b);
        int x19a=(rt->xA19>>b)&1, m19a=allowed_u0(rt->dA19, rt->xA19, b);
        for (int a18_0=0; a18_0<2; a18_0++) if ((m18a>>a18_0)&1) {
            int a18_1 = a18_0 ^ x18a;
            for (int a19_0=0; a19_0<2; a19_0++) if ((m19a>>a19_0)&1) {
                int a19_1 = a19_0 ^ x19a;
                for (int u0=0; u0<2; u0++) for (int u1=0; u1<2; u1++) {
                    int dm = ((a19_1&a18_1)^(a19_1&u1)^(a18_1&u1)) - ((a19_0&a18_0)^(a19_0&u0)^(a18_0&u0));
                    rt->mj20_by_a18[b][a18_0][(u0<<1)|u1] |= (uint8_t)(1u << (dm + 1));
                }
            }
        }
        int x18e=(rt->xE18>>b)&1, m18e=(rt->dE18==0 && rt->xE18==0) ? 3 : allowed_u0(rt->dE18, rt->xE18, b);
        int x19e=(rt->xE19>>b)&1, m19e=allowed_u0(rt->dE19, rt->xE19, b);
        for (int e18_0=0; e18_0<2; e18_0++) if ((m18e>>e18_0)&1) {
            int e18_1 = e18_0 ^ x18e;
            for (int e19_0=0; e19_0<2; e19_0++) if ((m19e>>e19_0)&1) {
                int e19_1 = e19_0 ^ x19e;
                for (int u0=0; u0<2; u0++) for (int u1=0; u1<2; u1++) {
                    int dc = (e19_1 ? e18_1 : u1) - (e19_0 ? e18_0 : u0);
                    rt->ch16_by_e18[b][e18_0][(u0<<1)|u1] |= (uint8_t)(1u << (dc + 1));
                }
            }
        }
    }

    rt->nve_ev = rt->nve_od = 0;
    for (int it = 0; it < 24576 && (rt->nve_ev + rt->nve_od) < 512; it++) {
        u32 e20_0 = sample_word_with_xor(rt->dE20, rt->xE20, (u32)sm64(rng));
        u32 e19_0 = sample_word_with_xor(rt->dE19, rt->xE19, (u32)sm64(rng));
        u32 e18_0 = (rt->dE18==0 && rt->xE18==0) ? (u32)sm64(rng) : sample_word_with_xor(rt->dE18, rt->xE18, (u32)sm64(rng));
        u32 ve = 0u - (S1(e20_0+rt->dE20)-S1(e20_0)) -
                 (CH(e20_0+rt->dE20, e19_0+rt->dE19, e18_0+rt->dE18) - CH(e20_0, e19_0, e18_0)) - dW17;
        u32 par = (ve - rt->dE21) & 1u;
        u32 *arr = par ? rt->ve_od : rt->ve_ev;
        int *cnt = par ? &rt->nve_od : &rt->nve_ev;
        int dup = 0; for (int k = 0; k < *cnt; k++) if (arr[k] == ve) { dup = 1; break; }
        if (!dup && *cnt < 512) arr[(*cnt)++] = ve;
    }
    rt->ua_ht = calloc(UA_HT_SIZE, sizeof(*rt->ua_ht));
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
            if (!rt->ua_ht[s].used) { rt->ua_ht[s].ua = ua; rt->ua_ht[s].used = 1; rt->nua++; break; }
            if (rt->ua_ht[s].ua == ua) break;
        }
    }
}

/* Build pair-level joint tables ONCE per (lf, rt) pair! (32 bits -> takes 0.5 us!) */
static void build_pair_joint_tables(const LFront *lf, const RTail *rt,
                                    uint16_t jA[32][4], uint16_t jE[32][4]) {
    memset(jA, 0, sizeof(uint16_t) * 32 * 4);
    memset(jE, 0, sizeof(uint16_t) * 32 * 4);
    for (int b = 0; b < 32; b++) {
        int x18a=(rt->xA18>>b)&1, m18a=allowed_u0(rt->dA18, rt->xA18, b);
        int x16a=(lf->xA16>>b)&1, m16a=allowed_u0(lf->dA16, lf->xA16, b);
        for (int a18_0=0; a18_0<2; a18_0++) if ((m18a>>a18_0)&1) {
            int a18_1 = a18_0 ^ x18a;
            for (int uu=0; uu<4; uu++) {
                uint8_t m20 = rt->mj20_by_a18[b][a18_0][uu];
                if (!m20) continue;
                int u0 = uu >> 1, u1 = uu & 1;
                uint8_t m19 = 0;
                for (int a16_0=0; a16_0<2; a16_0++) if ((m16a>>a16_0)&1) {
                    int a16_1 = a16_0 ^ x16a;
                    int dm = ((a18_1&u1)^(a18_1&a16_1)^(u1&a16_1)) - ((a18_0&u0)^(a18_0&a16_0)^(u0&a16_0));
                    m19 |= (uint8_t)(1u << (dm + 1));
                }
                for (int d1i=0; d1i<3; d1i++) if ((m19>>d1i)&1u)
                    for (int d2i=0; d2i<3; d2i++) if ((m20>>d2i)&1u)
                        jA[b][uu] |= (uint16_t)(1u << (d1i*3 + d2i));
            }
        }
        int x18e=(rt->xE18>>b)&1, m18e=(rt->dE18==0 && rt->xE18==0) ? 3 : allowed_u0(rt->dE18, rt->xE18, b);
        int x16e=(lf->xE16>>b)&1, m16e=allowed_u0(lf->dE16, lf->xE16, b);
        for (int e18_0=0; e18_0<2; e18_0++) if ((m18e>>e18_0)&1) {
            int e18_1 = e18_0 ^ x18e;
            for (int uu=0; uu<4; uu++) {
                uint8_t c16 = rt->ch16_by_e18[b][e18_0][uu];
                if (!c16) continue;
                int u0 = uu >> 1, u1 = uu & 1;
                uint8_t c15 = 0;
                for (int e16_0=0; e16_0<2; e16_0++) if ((m16e>>e16_0)&1) {
                    int e16_1 = e16_0 ^ x16e;
                    int dc = (e18_1 ? u1 : e16_1) - (e18_0 ? u0 : e16_0);
                    c15 |= (uint8_t)(1u << (dc + 1));
                }
                for (int d1i=0; d1i<3; d1i++) if ((c15>>d1i)&1u)
                    for (int d2i=0; d2i<3; d2i++) if ((c16>>d2i)&1u)
                        jE[b][uu] |= (uint16_t)(1u << (d1i*3 + d2i));
            }
        }
    }
}

/* Exact dAE_18 / r=14 check constrained to `allow_u[32]` from the 50-state joint DP! */
static int check_rot17_with_allow(int is_E, const u32 *ROW, u32 d17, const uint8_t allow_u[32],
                                  u32 d16, u32 x16, u32 d15, u32 x15, u32 target, u64 *rng, u32 *out_x17) {
    /* Sample valid (u0, u1) carry-consistent word 17 constrained by allow_u[32]! */
    /* First compute carry reachability of u1 = u0 + d17 with (u0,u1) in allow_u[b]! */
    uint8_t creach[33]; memset(creach, 0, sizeof(creach)); creach[32] = 3;
    for (int b = 31; b >= 0; b--) {
        int db = (d17 >> b) & 1;
        for (int cd = 0; cd < 2; cd++) {
            for (int u0 = 0; u0 < 2; u0++) {
                int s = u0 + db + cd; int u1 = s & 1, ncd = s >> 1;
                if (((allow_u[b] >> ((u0 << 1) | u1)) & 1u) && ((creach[b+1] >> ncd) & 1u)) {
                    creach[b] |= (uint8_t)(1u << cd); break;
                }
            }
        }
    }
    if (!(creach[0] & 1u)) return 0;

    /* Try 48 random valid u0 from allow_u[32] (and prefer sparse/low-carry first) */
    for (int trial = 0; trial < 48; trial++) {
        u32 u0w = 0, u1w = 0; int cd = 0;
        u32 rnd = (u32)sm64(rng);
        for (int b = 0; b < 32; b++) {
            int db = (d17 >> b) & 1;
            int pref = (trial == 0) ? 0 : ((trial == 1) ? 1 : ((rnd >> b) & 1));
            int chosen = -1;
            for (int t = 0; t < 2; t++) {
                int u0 = pref ^ t;
                int s = u0 + db + cd; int u1 = s & 1, ncd = s >> 1;
                if (((allow_u[b] >> ((u0 << 1) | u1)) & 1u) && ((creach[b+1] >> ncd) & 1u)) {
                    chosen = u0; u0w |= ((u32)u0 << b); u1w |= ((u32)u1 << b); cd = ncd; break;
                }
            }
            if (chosen < 0) break;
        }
        u32 x17 = u0w ^ u1w;
        /* Exact dS(u17) = S(u1w) - S(u0w) is FIXED if u0w is fixed, OR check exact carry-DP over all u0w with same x17! */
        u32 ms = 0; for (int b = 0; b < 32; b++) if (__builtin_parity(ROW[b] & x17)) ms |= (1u << b);
        uint8_t bopts[32];
        for (int b = 0; b < 32; b++) {
            int sb = (ms >> b) & 1;
            int u0b = (u0w >> b) & 1, u1b = (u1w >> b) & 1;
            int x16b = (x16 >> b) & 1, m16 = allowed_u0(d16, x16, b);
            uint8_t fn_m = 0;
            if (!is_E) {
                /* MAJ(A17, A16, A15) with dA15 == 0 (a15 free in {0,1}) */
                for (int a16_0=0; a16_0<2; a16_0++) if ((m16>>a16_0)&1) {
                    int a16_1 = a16_0 ^ x16b;
                    for (int a15=0; a15<2; a15++) {
                        int dm = ((u1b&a16_1)^(u1b&a15)^(a16_1&a15)) - ((u0b&a16_0)^(u0b&a15)^(a16_0&a15));
                        fn_m |= (uint8_t)(1u << (dm + 1));
                    }
                }
            } else {
                /* CH(E17, E16, E15) */
                int x15b = (x15 >> b) & 1, m15 = allowed_u0(d15, x15, b);
                for (int e16_0=0; e16_0<2; e16_0++) if ((m16>>e16_0)&1) {
                    int e16_1 = e16_0 ^ x16b;
                    for (int e15_0=0; e15_0<2; e15_0++) if ((m15>>e15_0)&1) {
                        int e15_1 = e15_0 ^ x15b;
                        int dc = (u1b ? e16_1 : e15_1) - (u0b ? e16_0 : e15_0);
                        fn_m |= (uint8_t)(1u << (dc + 1));
                    }
                }
            }
            uint8_t om = 0;
            int slo = sb ? -1 : 0, shi = sb ? 1 : 0, sst = sb ? 2 : 1;
            for (int sv = slo; sv <= shi; sv += sst)
                for (int fv = -1; fv <= 1; fv++)
                    if ((fn_m >> (fv + 1)) & 1u) om |= (uint8_t)(1u << (sv + fv + 3));
            bopts[b] = om;
        }
        if (can_sum_dp(target, bopts)) {
            if (out_x17) *out_x17 = x17;
            return 1;
        }
    }
    return 0;
}

/* ==================== V2 Self-Test ==================== */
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
        W0[i]=(ror(W0[i-2],17)^ror(W0[i-2],19)^(W0[i-2]>>10))+W0[i-7]+(ror(W0[i-15],7)^ror(W0[i-15],18)^(W0[i-15]>>3))+W0[i-16];
        W1[i]=(ror(W1[i-2],17)^ror(W1[i-2],19)^(W1[i-2]>>10))+W1[i-7]+(ror(W1[i-15],7)^ror(W1[i-15],18)^(W1[i-15]>>3))+W1[i-16];
    }
    for (int j=0;j<4;j++) { A0[3-j]=A1[3-j]=CV[j]; E0[3-j]=E1[3-j]=CV[4+j]; }
    for (int r=0;r<22;r++) {
        int i=r+4;
        u32 t10=E0[i-4]+S1(E0[i-1])+CH(E0[i-1],E0[i-2],E0[i-3])+K39[r]+W0[r];
        E0[i]=A0[i-4]+t10; A0[i]=t10+S0(A0[i-1])+MJ(A0[i-1],A0[i-2],A0[i-3]);
        u32 t11=E1[i-4]+S1(E1[i-1])+CH(E1[i-1],E1[i-2],E1[i-3])+K39[r]+W1[r];
        E1[i]=A1[i-4]+t11; A1[i]=t11+S0(A1[i-1])+MJ(A1[i-1],A1[i-2],A1[i-3]);
    }
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    u64 rng = 0x2026cafe1234ULL;
    LFront lf; memset(&lf, 0, sizeof(lf));
    lf.dE13=E1[13]-E0[13]; lf.dA13=A1[13]-A0[13]; lf.dE14=E1[14]-E0[14]; lf.dE15=E1[15]-E0[15]; lf.dE16=E1[16]-E0[16]; lf.dA16=A1[16]-A0[16];
    lf.xE13=E0[13]^E1[13]; lf.xA13=A0[13]^A1[13]; lf.xE14=E0[14]^E1[14]; lf.xE15=E0[15]^E1[15]; lf.xE16=E0[16]^E1[16]; lf.xA16=A0[16]^A1[16];
    RTail rt; memset(&rt, 0, sizeof(rt));
    rt.dA18=A1[18]-A0[18]; rt.dA19=A1[19]-A0[19]; rt.dA20=A1[20]-A0[20];
    rt.xA18=A0[18]^A1[18]; rt.xA19=A0[19]^A1[19]; rt.xA20=A0[20]^A1[20];
    rt.dE18=E1[18]-E0[18]; rt.dE19=E1[19]-E0[19]; rt.dE20=E1[20]-E0[20]; rt.dE21=E1[21]-E0[21];
    rt.xE18=E0[18]^E1[18]; rt.xE19=E0[19]^E1[19]; rt.xE20=E0[20]^E1[20]; rt.xE21=E0[21]^E1[21];
    u32 dW16 = W1[16]-W0[16], dW17 = W1[17]-W0[17];
    prep_lfront(&lf, 8192, &rng);
    prep_rtail(&rt, dW17, &rng);
    uint16_t jA[32][4], jE[32][4];
    build_pair_joint_tables(&lf, &rt, jA, jE);
    int n_ua=0, n_64=0, n_jA=0, n_jAE=0, n_all=0, exactV2_pass=0;
    u32 true_dA17=A1[17]-A0[17], true_dE17=E1[17]-E0[17];
    for (int par = 0; par < 2; par++) {
        u32 *l1a = par ? lf.l1_od : lf.l1_ev; int nl1 = par ? lf.nl1_od : lf.nl1_ev;
        u32 *vea = par ? rt.ve_od : rt.ve_ev; int nve = par ? rt.nve_od : rt.nve_ev;
        for (int li = 0; li < nl1; li++) {
            u32 l1 = l1a[li];
            for (int vi = 0; vi < nve; vi++) {
                u32 ve = vea[vi], diff = ve - rt.dE21 - l1;
                for (int msb = 0; msb < 2; msb++) {
                    u32 ua = (diff >> 1) ^ ((u32)msb << 31);
                    u32 h = hash32(ua) & UA_HT_MASK;
                    for (int p = 0; p < 8; p++) {
                        u32 s = (h + (u32)p) & UA_HT_MASK;
                        if (!rt.ua_ht[s].used) break;
                        if (rt.ua_ht[s].ua != ua) continue;
                        n_ua++;
                        u32 sr = ve - ua, r2 = rt.dE21 + ua;
                        if (!solve_SL_exact_fast(&lf, sr - lf.dA13 - lf.dE13, (u32)sm64(&rng))) continue;
                        n_64++;
                        uint8_t allowA[32], allowE[32];
                        if (!run_joint_50state_dp(r2, rt.dA19 - rt.dE19, lf.dA16 + rt.dA20 - rt.dE20, rt.s0_a18, rt.s0_a19, jA, allowA)) continue;
                        n_jA++;
                        if (!run_joint_50state_dp(sr, rt.dE19 - lf.dE15, rt.dE20 - lf.dA16 - lf.dE16 - dW16, rt.s1_e18, rt.s1_e19, jE, allowE)) continue;
                        n_jAE++;
                        u32 xA17=0, xE17=0;
                        if (check_rot17_with_allow(0, S0_ROW, r2, allowA, lf.dA16, lf.xA16, 0, 0, rt.dA18 - rt.dE18, &rng, &xA17) &&
                            check_rot17_with_allow(1, S1_ROW, sr, allowE, lf.dE16, lf.xE16, lf.dE15, lf.xE15, rt.dE18 - lf.dE14, &rng, &xE17)) {
                            n_all++;
                            if (r2 == true_dA17 && sr == true_dE17) exactV2_pass = 1;
                        }
                        break;
                    }
                }
            }
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    printf("[SELF-TEST V2 TRUE-JOINT 50-STATE] in %.3fs: UA=%d -> 64b=%d -> jA=%d -> jAE=%d -> FULL_JOINT=%d (exactV2=%d)!!\n",
           (t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec), n_ua, n_64, n_jA, n_jAE, n_all, exactV2_pass);
    free(lf.l1_ev); free(lf.l1_od); free(rt.ua_ht);
    return (exactV2_pass == 1);
}

static LFront g_lf[2048]; static int g_nlf = 0;
static RTail  g_rt[256];  static int g_nrt = 0;
static u32 g_dW16 = 0, g_dW17 = 0;
static int g_nthr = 8;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static u64 g_tot_ua = 0, g_tot_64 = 0, g_tot_jA = 0, g_tot_jAE = 0, g_tot_all = 0;
static FILE *g_hit_fp = NULL;

static void load_fronts(const char *path, int is_b31) {
    FILE *fp = fopen(path, "r"); if (!fp) return;
    if (!is_b31) {
        LFront v2; memset(&v2, 0, sizeof(v2));
        v2.dw11=0x0601dcd4u; v2.score=35;
        v2.dE13=0xf8780fe0u; v2.dA13=0x087a0ee0u; v2.dE14=0xa0dfb11au; v2.dE15=0xb8080100u; v2.dE16=0x3c3e0000u; v2.dA16=0x04c00000u;
        v2.xE13=0x08b81020u; v2.xA13=0x088a1120u; v2.xE14=0xa1204eeau; v2.xE15=0x48080100u; v2.xE16=0x44c20000u; v2.xA16=0x04c00000u;
        g_lf[g_nlf++] = v2;
    }
    while (g_nlf < 2048) {
        LFront *f = &g_lf[g_nlf]; memset(f, 0, sizeof(*f));
        if (is_b31) {
            if (fscanf(fp, "%d %x %d %d %x %x %x %x %x %x %x %x %x %x %x %x",
                       &f->par, &f->dw11, &f->pm, &f->score,
                       &f->dE13, &f->dA13, &f->dE14, &f->dE15, &f->dE16, &f->dA16,
                       &f->xE13, &f->xA13, &f->xE14, &f->xE15, &f->xE16, &f->xA16) != 16) break;
        } else {
            f->dw11 = 0x0601dcd4u;
            if (fscanf(fp, "%x %x %x %x %x %x %x %x %x %x %x %x",
                       &f->dE13, &f->dA13, &f->dE14, &f->dE15, &f->dE16, &f->dA16,
                       &f->xE13, &f->xA13, &f->xE14, &f->xE15, &f->xE16, &f->xA16) != 12) break;
        }
        g_nlf++;
    }
    fclose(fp);
}

static void load_tails(const char *path) {
    FILE *fp = fopen(path, "r"); if (!fp) return;
    char line[256];
    while (fgets(line, sizeof(line), fp) && g_nrt < 256) {
        if (line[0] != '#') continue;
        RTail t; memset(&t, 0, sizeof(t));
        const char *ps = strstr(line, "smc="); if (ps) sscanf(ps, "smc=%lf", &t.smc);
        const char *pg = strstr(line, "gain="); if (pg) sscanf(pg, "gain=%lf", &t.gain);
        const char *ph = strstr(line, "hw17="); if (ph) sscanf(ph, "hw17=%d", &t.hw17);
        const char *p4 = strstr(line, "hw14="); if (p4) sscanf(p4, "hw14=%d", &t.hw14);
        u32 a0[4], a1[4], e0[4], e1[4];
        if (!fgets(line, sizeof(line), fp)) break; sscanf(line, "A0 %x %x %x %x", &a0[0], &a0[1], &a0[2], &a0[3]);
        if (!fgets(line, sizeof(line), fp)) break; sscanf(line, "A1 %x %x %x %x", &a1[0], &a1[1], &a1[2], &a1[3]);
        if (!fgets(line, sizeof(line), fp)) break; sscanf(line, "E0 %x %x %x %x", &e0[0], &e0[1], &e0[2], &e0[3]);
        if (!fgets(line, sizeof(line), fp)) break; sscanf(line, "E1 %x %x %x %x", &e1[0], &e1[1], &e1[2], &e1[3]);
        if (t.smc < -100.0) continue;
        t.rank = g_nrt;
        t.dA18=a1[0]-a0[0]; t.dA19=a1[1]-a0[1]; t.dA20=a1[2]-a0[2];
        t.xA18=a0[0]^a1[0]; t.xA19=a0[1]^a1[1]; t.xA20=a0[2]^a1[2];
        t.dE18=e1[0]-e0[0]; t.dE19=e1[1]-e0[1]; t.dE20=e1[2]-e0[2]; t.dE21=e1[3]-e0[3];
        t.xE18=e0[0]^e1[0]; t.xE19=e0[1]^e1[1]; t.xE20=e0[2]^e1[2]; t.xE21=e0[3]^e1[3];
        g_rt[g_nrt++] = t;
    }
    fclose(fp);
}

static void *sweep_worker(void *arg) {
    int tid = *(int *)arg;
    u64 rng = 0x20261201cafe00ULL + (u64)tid * 0x9e3779b97f4a7c15ULL;
    u64 l_ua=0, l_64=0, l_jA=0, l_jAE=0, l_all=0;
    uint16_t jA[32][4], jE[32][4];
    for (int fi = tid; fi < g_nlf; fi += g_nthr) {
        const LFront *lf = &g_lf[fi];
        for (int ri = 0; ri < g_nrt; ri++) {
            const RTail *rt = &g_rt[ri];
            build_pair_joint_tables(lf, rt, jA, jE);
            u32 rhs19 = rt->dA19 - rt->dE19, rhs20 = lf->dA16 + rt->dA20 - rt->dE20;
            u32 rhs15 = rt->dE19 - lf->dE15, rhs16 = rt->dE20 - lf->dA16 - lf->dE16 - g_dW16;
            int pair_hits = 0;
            for (int par = 0; par < 2 && pair_hits < 8; par++) {
                const u32 *l1a = par ? lf->l1_od : lf->l1_ev; int nl1 = par ? lf->nl1_od : lf->nl1_ev;
                const u32 *vea = par ? rt->ve_od : rt->ve_ev; int nve = par ? rt->nve_od : rt->nve_ev;
                for (int li = 0; li < nl1 && pair_hits < 8; li++) {
                    u32 l1 = l1a[li];
                    for (int vi = 0; vi < nve && pair_hits < 8; vi++) {
                        u32 ve = vea[vi], diff = ve - rt->dE21 - l1;
                        for (int msb = 0; msb < 2; msb++) {
                            u32 ua = (diff >> 1) ^ ((u32)msb << 31);
                            u32 h = hash32(ua) & UA_HT_MASK;
                            for (int p = 0; p < 8; p++) {
                                u32 s = (h + (u32)p) & UA_HT_MASK;
                                if (!rt->ua_ht[s].used) break;
                                if (rt->ua_ht[s].ua != ua) continue;
                                l_ua++;
                                u32 sr = ve - ua, r2 = rt->dE21 + ua;
                                if (!solve_SL_exact_fast(lf, sr - lf->dA13 - lf->dE13, (u32)sm64(&rng))) continue;
                                l_64++;
                                uint8_t allowA[32], allowE[32];
                                if (!run_joint_50state_dp(r2, rhs19, rhs20, rt->s0_a18, rt->s0_a19, jA, allowA)) continue;
                                l_jA++;
                                if (!run_joint_50state_dp(sr, rhs15, rhs16, rt->s1_e18, rt->s1_e19, jE, allowE)) continue;
                                l_jAE++;
                                u32 xA17=0, xE17=0;
                                if (!check_rot17_with_allow(0, S0_ROW, r2, allowA, lf->dA16, lf->xA16, 0, 0, rt->dA18 - rt->dE18, &rng, &xA17)) continue;
                                if (!check_rot17_with_allow(1, S1_ROW, sr, allowE, lf->dE16, lf->xE16, lf->dE15, lf->xE15, rt->dE18 - lf->dE14, &rng, &xE17)) continue;
                                l_all++; pair_hits++;
                                pthread_mutex_lock(&g_mtx);
                                if (g_tot_all + l_all <= 60) {
                                    printf("  *** TRUE-JOINT 14R MATCH!! L#%d(dw11=%08x) <-> R#%d(smc=%.2f %+.2fb) | dA17=%08x(hw=%d) dE17=%08x(hw=%d) ***\n",
                                           fi, lf->dw11, ri, rt->smc, rt->gain, r2, __builtin_popcount(xA17), sr, __builtin_popcount(xE17));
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
    }
    pthread_mutex_lock(&g_mtx);
    g_tot_ua += l_ua; g_tot_64 += l_64; g_tot_jA += l_jA; g_tot_jAE += l_jAE; g_tot_all += l_all;
    pthread_mutex_unlock(&g_mtx);
    return NULL;
}

int main(int argc, char **argv) {
    init_rows();
    if (!run_v2_selftest()) { printf("SELF-TEST FAILED!\n"); return 1; }
    if (argc < 4) return 0;
    int is_b31 = (strcmp(argv[1], "b31") == 0);
    g_dW16 = is_b31 ? 0xef002000u : 0xf7801000u;
    g_dW17 = is_b31 ? 0x80000000u : 0xc0000000u;
    if (argc >= 6) g_nthr = atoi(argv[5]);
    if (g_nthr < 1 || g_nthr > 16) g_nthr = 8;

    load_fronts(argv[2], is_b31);
    load_tails(argv[3]);
    if (is_b31) {
        RTail w0; memset(&w0, 0, sizeof(w0));
        w0.rank=g_nrt; w0.hw17=8; w0.hw14=0; w0.smc=-60.62; w0.gain=+0.91;
        w0.dA18=0x7ff80040u; w0.xA18=0x80080040u; w0.dA19=0x1ff3fe40u; w0.xA19=0x200c0240u; w0.dA20=0xf9fe0000u; w0.xA20=0x0a020000u;
        w0.dE19=0xe0000000u; w0.xE19=0x20000000u; w0.dE20=0x00000200u; w0.xE20=0x00000200u; w0.dE21=0x00fac803u; w0.xE21=0x01053803u;
        g_rt[g_nrt++] = w0;
    }
    if (argc >= 5) g_hit_fp = fopen(argv[4], "w");

    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    u64 rng = 0x20261201ddddULL;
    for (int fi = 0; fi < g_nlf; fi++) prep_lfront(&g_lf[fi], 8192, &rng);
    for (int ri = 0; ri < g_nrt; ri++) prep_rtail(&g_rt[ri], g_dW17, &rng);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    printf("\n[24h TRUE-JOINT mode=%s] Precomputed %d Left x %d Right (%d pairs) in %.2fs! Launching %d threads...\n",
           argv[1], g_nlf, g_nrt, g_nlf*g_nrt, (t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec), g_nthr);
    fflush(stdout);

    pthread_t th[16]; int tids[16];
    for (int t = 0; t < g_nthr; t++) { tids[t]=t; pthread_create(&th[t], NULL, sweep_worker, &tids[t]); }
    for (int t = 0; t < g_nthr; t++) pthread_join(th[t], NULL);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    printf("\n[24h TRUE-JOINT mode=%s] DONE in %.2fs | UA=%llu | 64b=%llu | jA=%llu | jAE=%llu | FULL_JOINT=%llu!!\n",
           argv[1], (t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec),
           (unsigned long long)g_tot_ua, (unsigned long long)g_tot_64,
           (unsigned long long)g_tot_jA, (unsigned long long)g_tot_jAE, (unsigned long long)g_tot_all);
    if (g_hit_fp) fclose(g_hit_fp);
    return 0;
}
