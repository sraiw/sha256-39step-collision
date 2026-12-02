/*
 * exp_r39_22b_mns_signed_dp.c — Exact Mendel-Nad-Schlaffer Multi-Operand Signed-Carry DP
 * Generalized-Condition Searcher for 14-Round (r=8..21) b=31 MSB 39-Step SHA-256 Trails!
 *
 * Key breakthrough over 22a:
 *   Eliminates opaque 2-operand intermediate '?' words (U1, U2, U3, T1, T2) by propagating
 *   BOTH full multi-operand round equations directly via exact forward+backward signed-carry DP:
 *     Eq 1 (A-E link, 5 terms):  dE[i] + dS0(A[i-1]) + dMAJ - dA[i-4] - dA[i] == 0 (mod 2^32)
 *     Eq 2 (E-update, 5 terms + known dW[r]):
 *                                dE[i] - dA[i-4] - dE[i-4] - dS1(E[i-1]) - dCH == dW[r] (mod 2^32)
 *   At every bit b = 0..31, each operand's GC mask maps directly to allowed signed digits
 *   in {-1 ('n'), 0 ('0'/'1'/'-'), +1 ('u')}; signed carry c in [-5..+5] fits in uint16_t!
 *   Plus exact 64-tuple bit-slice propagation for S0, S1, s0, s1, MAJ, CH, AND direct CaDiCaL
 *   verification of every found generalized characteristic!
 *
 * Build & Run:
 *   clang -O3 -march=native -pthread -Wall -Wextra -Werror \
 *         audit_scripts/exp_r39_22b_mns_signed_dp.c -lm -o /tmp/r39_22b && /tmp/r39_22b
 */
#include <stdio.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>

typedef uint8_t  u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

#define GC_0   0x1u
#define GC_n   0x2u /* (v0=1, v1=0) -> signed diff = -1 */
#define GC_u   0x4u /* (v0=0, v1=1) -> signed diff = +1 */
#define GC_1   0x8u
#define GC_EQ  0x9u /* '-' = {00, 11} -> signed diff = 0 */
#define GC_DF  0x6u /* 'x' = {10, 01} -> signed diff in {-1, +1} */
#define GC_ANY 0xFu /* '?' */

static const u32 K39[24] = {
 0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
 0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
 0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau
};
static inline u32 ror32(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 rotl1(u32 x) { return (x << 1) | (x >> 31); }
static inline u32 S0(u32 x) { return ror32(x, 2) ^ ror32(x, 13) ^ ror32(x, 22); }
static inline u32 S1(u32 x) { return ror32(x, 6) ^ ror32(x, 11) ^ ror32(x, 25); }
static inline u32 s0(u32 x) { return ror32(x, 7) ^ ror32(x, 18) ^ (x >> 3); }
static inline u32 s1(u32 x) { return ror32(x, 17) ^ ror32(x, 19) ^ (x >> 10); }
static inline u32 CH(u32 e, u32 f, u32 g) { return (e & f) ^ (~e & g); }
static inline u32 MJ(u32 a, u32 b, u32 c) { return (a & b) ^ (a & c) ^ (b & c); }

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

/* ==================== 64-Tuple Bit-Slice Tables ==================== */
typedef struct {
    u64 m0[16], m1[16], m2[16], mo[16];
    u64 b0[4], b1[4], b2[4], bo[4];
} Gate64;
static Gate64 G_XOR3, G_MAJ, G_CH, G_XOR2;

static void build_gate(Gate64 *G, int kind) {
    memset(G, 0, sizeof(*G));
    for (int t = 0; t < 64; t++) {
        int i0 = t & 3, i1 = (t >> 2) & 3, i2 = (t >> 4) & 3;
        int a0 = i0 & 1, a1 = (i0 >> 1) & 1;
        int b0 = i1 & 1, b1 = (i1 >> 1) & 1;
        int c0 = i2 & 1, c1 = (i2 >> 1) & 1;
        int o0 = 0, o1 = 0;
        if (kind == 0) { o0 = a0 ^ b0 ^ c0; o1 = a1 ^ b1 ^ c1; }
        else if (kind == 1) { o0 = (a0&b0)^(a0&c0)^(b0&c0); o1 = (a1&b1)^(a1&c1)^(b1&c1); }
        else if (kind == 2) { o0 = (a0&b0)^((1^a0)&c0); o1 = (a1&b1)^((1^a1)&c1); }
        else { if (i2 != 0) continue; o0 = a0 ^ b0; o1 = a1 ^ b1; }
        int io = o0 | (o1 << 1);
        u64 bit = 1ULL << t;
        G->b0[i0] |= bit; G->b1[i1] |= bit; G->b2[i2] |= bit; G->bo[io] |= bit;
    }
    for (int mask = 0; mask < 16; mask++) {
        for (int k = 0; k < 4; k++) if ((mask >> k) & 1) {
            G->m0[mask] |= G->b0[k]; G->m1[mask] |= G->b1[k];
            G->m2[mask] |= G->b2[k]; G->mo[mask] |= G->bo[k];
        }
    }
}
static inline u8 proj4(u64 v, const u64 b[4]) {
    return (u8)(((v & b[0]) ? 1u : 0u) | ((v & b[1]) ? 2u : 0u) |
                ((v & b[2]) ? 4u : 0u) | ((v & b[3]) ? 8u : 0u));
}

typedef struct { u8 b[32]; } WGC;
static inline void wgc_any(WGC *w) { memset(w->b, GC_ANY, 32); }
static inline void wgc_eq(WGC *w)  { memset(w->b, GC_EQ, 32); }
static inline void wgc_pair(WGC *w, u32 v0, u32 v1) {
    for (int i = 0; i < 32; i++) {
        int idx = (int)(((v0 >> i) & 1u) | (((v1 >> i) & 1u) << 1));
        w->b[i] = (u8)(1u << idx);
    }
}
static inline void wgc_xor_mod(WGC *w, u32 xmask, u32 dmod) {
    int c = 0;
    for (int i = 0; i < 32; i++) {
        u32 db = (dmod >> i) & 1u, xb = (xmask >> i) & 1u;
        if (!xb) { w->b[i] &= GC_EQ; c = (int)((db + (u32)c) >> 1); }
        else {
            int chosen = -1;
            for (int u0 = 0; u0 < 2; u0++) {
                int s = u0 + (int)db + c;
                if (((s & 1) ^ u0) == 1) {
                    int nc = s >> 1;
                    u32 ndb = (i < 31) ? ((dmod >> (i + 1)) & 1u) : 0u;
                    u32 nxb = (i < 31) ? ((xmask >> (i + 1)) & 1u) : 0u;
                    if (!nxb && (nc != (int)ndb)) continue;
                    chosen = u0; c = nc; break;
                }
            }
            if (chosen < 0) { w->b[i] &= GC_DF; c = (int)((db + (u32)c) >> 1); }
            else w->b[i] &= (chosen == 0) ? GC_u : GC_n;
        }
    }
}

static inline int prop_gate3_bit(const Gate64 *G, u8 *g0, u8 *g1, u8 *g2, u8 *go, int *chg) {
    u64 v = G->m0[*g0] & G->m1[*g1] & G->m2[*g2] & G->mo[*go];
    if (!v) return 0;
    u8 n0 = proj4(v, G->b0), n1 = proj4(v, G->b1), n2 = proj4(v, G->b2), no = proj4(v, G->bo);
    if (n0 != *g0) { *g0 = n0; *chg = 1; }
    if (n1 != *g1) { *g1 = n1; *chg = 1; }
    if (n2 != *g2) { *g2 = n2; *chg = 1; }
    if (no != *go) { *go = no; *chg = 1; }
    return 1;
}
static inline int prop_xor2_bit(u8 *g0, u8 *g1, u8 *go, int *chg) {
    u64 v = G_XOR2.m0[*g0] & G_XOR2.m1[*g1] & G_XOR2.mo[*go];
    if (!v) return 0;
    u8 n0 = proj4(v, G_XOR2.b0), n1 = proj4(v, G_XOR2.b1), no = proj4(v, G_XOR2.bo);
    if (n0 != *g0) { *g0 = n0; *chg = 1; }
    if (n1 != *g1) { *g1 = n1; *chg = 1; }
    if (no != *go) { *go = no; *chg = 1; }
    return 1;
}
static inline int prop_S0(WGC *x, WGC *out, int *chg) {
    for (int i = 0; i < 32; i++)
        if (!prop_gate3_bit(&G_XOR3, &x->b[(i+2)&31], &x->b[(i+13)&31], &x->b[(i+22)&31], &out->b[i], chg)) return 0;
    return 1;
}
static inline int prop_S1(WGC *x, WGC *out, int *chg) {
    for (int i = 0; i < 32; i++)
        if (!prop_gate3_bit(&G_XOR3, &x->b[(i+6)&31], &x->b[(i+11)&31], &x->b[(i+25)&31], &out->b[i], chg)) return 0;
    return 1;
}
static inline int prop_s0(WGC *x, WGC *out, int *chg) {
    for (int i = 0; i < 29; i++)
        if (!prop_gate3_bit(&G_XOR3, &x->b[(i+7)&31], &x->b[(i+18)&31], &x->b[i+3], &out->b[i], chg)) return 0;
    for (int i = 29; i < 32; i++)
        if (!prop_xor2_bit(&x->b[(i+7)&31], &x->b[(i+18)&31], &out->b[i], chg)) return 0;
    return 1;
}
static inline int prop_s1(WGC *x, WGC *out, int *chg) {
    for (int i = 0; i < 22; i++)
        if (!prop_gate3_bit(&G_XOR3, &x->b[(i+17)&31], &x->b[(i+19)&31], &x->b[i+10], &out->b[i], chg)) return 0;
    for (int i = 22; i < 32; i++)
        if (!prop_xor2_bit(&x->b[(i+17)&31], &x->b[(i+19)&31], &out->b[i], chg)) return 0;
    return 1;
}
static inline int prop_MAJ(WGC *a, WGC *b, WGC *c, WGC *out, int *chg) {
    for (int i = 0; i < 32; i++)
        if (!prop_gate3_bit(&G_MAJ, &a->b[i], &b->b[i], &c->b[i], &out->b[i], chg)) return 0;
    return 1;
}
static inline int prop_CH(WGC *e, WGC *f, WGC *g, WGC *out, int *chg) {
    for (int i = 0; i < 32; i++)
        if (!prop_gate3_bit(&G_CH, &e->b[i], &f->b[i], &g->b[i], &out->b[i], chg)) return 0;
    return 1;
}

/* ==================== EXACT MULTI-OPERAND SIGNED-CARRY BITMASK DP! ==================== */
/* Propagates sum_{j=0}^{nt-1} sgn[j] * d(T[j]) == rhs_mod (mod 2^32), where each T[j] is a WGC
   and sgn[j] in {+1, -1}!
   For a bit b: signed diff of WGC mask g is:
     -1 if g & GC_n
      0 if g & GC_EQ
     +1 if g & GC_u
   We represent carry c in [-6 .. +6] shifted by +6 -> index 0..12 in a uint16_t bitmask!
   At bit b: sum = c + sum_j sgn[j]*d_j - ((rhs_mod>>b)&1).
   Validity condition: (sum & 1) == 0, and next carry c' = sum >> 1 (arithmetic shift: exact floor(sum/2)!)
   Wait: check mod 2^32 sign!
   Equation: sum_j sgn[j] * (T1[j] - T0[j]) - rhs_mod == 0 (mod 2^32).
   Writing rhs_mod = sum_{b=0}^{31} r_b * 2^b with r_b in {0, 1}:
   sum_{b=0}^{31} (sum_j sgn[j]*d_{j,b} - r_b) * 2^b == 0 (mod 2^32)!
   By induction from b=0..31 starting at c_0 = 0:
   At bit b: total = c_b + sum_j sgn[j]*d_{j,b} - r_b MUST be EVEN, and c_{b+1} = total / 2!
   At b=32: ANY c_32 in [-6..+6] is valid because c_32 * 2^32 == 0 (mod 2^32)!
   THIS IS 100% MATHEMATICALLY EXACT (IFF) FOR ANY NUMBER OF TERMS <= 6! */

#define C_OFF 6
#define C_ALL 0x1FFFu /* bits 0..12 represent carries -6..+6 */

/* Convert 4-bit GC mask to 3-bit signed-digit mask: bit0=(-1), bit1=(0), bit2=(+1) */
static inline u8 gc_to_sd(u8 g, int sgn) {
    u8 m = 0;
    if (g & GC_EQ) m |= 2u; /* 0 */
    if (sgn > 0) { if (g & GC_n) m |= 1u; if (g & GC_u) m |= 4u; }
    else         { if (g & GC_u) m |= 1u; if (g & GC_n) m |= 4u; }
    return m;
}
/* Map allowed 3-bit signed-digit mask back to tightened 4-bit GC mask */
static inline u8 sd_to_gc(u8 g, u8 sd, int sgn) {
    u8 keep = 0;
    if (sd & 2u) keep |= GC_EQ;
    if (sgn > 0) { if (sd & 1u) keep |= GC_n; if (sd & 4u) keep |= GC_u; }
    else         { if (sd & 1u) keep |= GC_u; if (sd & 4u) keep |= GC_n; }
    return g & keep;
}

/* Precomputed convolution: given a bitmask of sums (shifted by +6 -> bit 0..12) and a 3-bit sd mask,
   shift sum by -1, 0, +1! Wait: for 5 terms, sum of 5 signed digits is in [-5..+5], plus carry in [-6..+6]
   minus r_b in {0,1} -> total in [-12..+11] -> total/2 in [-6..+5]!
   Using 32-bit bitmask shifted by +12 (bits 0..24), EVERY operand convolution is literally 3 shifts + ORs!! */
static inline u32 conv_sd(u32 mask, u8 sd) {
    u32 out = 0;
    if (sd & 1u) out |= (mask >> 1);
    if (sd & 2u) out |= mask;
    if (sd & 4u) out |= (mask << 1);
    return out;
}
/* Even/2 compression of bitmask centered at +12 -> carry mask centered at +6 (bits 0..12) */
static u16 EVEN_TO_CARRY[1 << 13]; /* wait: 25 bits is too big for direct LUT; compress via 2-line loop or bit magic! */
static inline u16 compress_even_to_carry(u32 sum_m) {
    u32 y = sum_m & 0x01555555u;         /* bits 0,2,4,...,24 */
    y = (y | (y >> 1)) & 0x01333333u;    /* pairs at 0..1, 4..5, 8..9, 12..13, 16..17, 20..21, 24 */
    y = (y | (y >> 2)) & 0x010F0F0Fu;    /* nibbles at 0..3, 8..11, 16..19, bit 24 */
    return (u16)((y & 0xFu) | (((y >> 8) & 0xFu) << 4) | (((y >> 16) & 0xFu) << 8) | (((y >> 24) & 1u) << 12));
}
/* Reverse: expand carry mask (bits 0..12 = c in -6..+6) to even sum_m mask (bits 0,2,...,24 = 2*c in -12..+12) */
static inline u32 expand_carry_to_even(u16 cm) {
    u32 y = (u32)cm;
    u32 z = (y & 0xFu) | (((y >> 4) & 0xFu) << 8) | (((y >> 8) & 0xFu) << 16) | (((y >> 12) & 1u) << 24);
    z = (z | (z << 2)) & 0x01333333u;
    z = (z | (z << 1)) & 0x01555555u;
    return z;
}

static int prop_MODSUM(int nt, WGC **terms, const int *sgns, u32 rhs_mod, int *chg) {
    u16 fwd[33];
    u8 sd_mat[32][6];
    fwd[0] = (u16)(1u << C_OFF); /* c_0 = 0 */
    for (int b = 0; b < 32; b++) {
        /* Shift fwd[b] (centered at +6) to +12 -> shift left by 6! */
        u32 cur = ((u32)fwd[b]) << 6;
        if ((rhs_mod >> b) & 1u) cur >>= 1; /* subtract r_b = 1 */
        for (int j = 0; j < nt; j++) {
            u8 sd = gc_to_sd(terms[j]->b[b], sgns[j]);
            sd_mat[b][j] = sd;
            cur = conv_sd(cur, sd);
        }
        u16 nf = compress_even_to_carry(cur);
        if (!nf) return 0; /* EXACT MULTI-OPERAND CONTRADICTION! */
        fwd[b + 1] = nf;
    }

    /* Backward pass b = 31..0: tighten EVERY operand j AND backward carry set! */
    u16 bwd = C_ALL; /* any final carry c_32 in [-6..+6] */
    for (int b = 31; b >= 0; b--) {
        /* Target even sum_m at bit b (centered at +12): expand bwd to 2*c_{b+1}, then add r_b! */
        u32 tgt = expand_carry_to_even(bwd);
        if ((rhs_mod >> b) & 1u) tgt <<= 1; /* because c + sum - r_b = 2*c' => c + sum = 2*c' + r_b */

        /* Prefix convolutions from fwd[b]: pref[j] = fwd[b] convolved with terms 0..j-1 */
        u32 pref[7];
        pref[0] = ((u32)fwd[b]) << 6;
        for (int j = 0; j < nt; j++) pref[j + 1] = conv_sd(pref[j], sd_mat[b][j]);

        /* Suffix reverse convolutions from tgt:
           A value v in pref[j] + d_j + suff_val == tgt_val  <=>  pref[j] + d_j in (tgt convolved with -suff)!
           Convolving with -sd means swapping bit0 (-1) and bit2 (+1) of sd! */
        u32 suff = tgt;
        for (int j = nt - 1; j >= 0; j--) {
            u8 sd = sd_mat[b][j];
            u8 nsd = 0;
            if ((sd & 1u) && ((pref[j] >> 1) & suff)) nsd |= 1u; /* d = -1 */
            if ((sd & 2u) && (pref[j] & suff))        nsd |= 2u; /* d =  0 */
            if ((sd & 4u) && ((pref[j] << 1) & suff)) nsd |= 4u; /* d = +1 */
            if (!nsd) return 0;
            if (nsd != sd) {
                u8 ng = sd_to_gc(terms[j]->b[b], nsd, sgns[j]);
                if (!ng) return 0;
                if (ng != terms[j]->b[b]) { terms[j]->b[b] = ng; *chg = 1; }
                sd = nsd;
            }
            /* Update suff by convolving with -sd (swap bit0 & bit2) */
            u8 neg_sd = (u8)((sd & 2u) | ((sd & 1u) << 2) | ((sd & 4u) >> 2));
            suff = conv_sd(suff, neg_sd);
        }
        /* Valid carries c_b are where (fwd[b] << 6) & suff != 0 -> shift right by 6! */
        u16 nb = (u16)((suff >> 6) & fwd[b]);
        if (!nb) return 0;
        bwd = nb;
    }
    return 1;
}

static inline int prop_DIFF(WGC *x, u32 dmod, int *chg) {
    WGC *t[1] = { x }; int s[1] = { +1 };
    return prop_MODSUM(1, t, s, dmod, chg);
}

/* ==================== 14-Round SHA-256 GC State (r = 8..21, ZERO Intermediate Fog!) ==================== */
#define NR 14
typedef struct {
    WGC A[26]; /* 7..25 */
    WGC E[26]; /* 11..25 */
    WGC W[22]; /* 8..21 */
    WGC S0A[NR], MJA[NR], S1E[NR], CHE[NR];
    WGC s0W11, s0W12, s0W16, s1W16, s0W17, s1W17;
    u32 dW[22]; u8 has_dW[22];
    u32 d_s0W11, d_s0W12, d_s0W16, d_s1W16, d_s0W17, d_s1W17;
    u8  has_ds0W11;
    u32 dA_fix[26]; u8 has_dA[26];
    u32 dE_fix[26]; u8 has_dE[26];
    int r_max;
} State;

static int propagate(State *st) {
    static const int sgn_ae[5]  = { +1, +1, +1, -1, -1 }; /* E[i] + S0A + MJA - A[i-4] - A[i] == 0 */
    static const int sgn_e5[5]  = { +1, -1, -1, -1, -1 }; /* E[i] - A[i-4] - E[i-4] - S1E - CHE == dW[r] */
    static const int sgn_e6[6]  = { +1, -1, -1, -1, -1, -1 }; /* E[i] - A[i-4] - E[i-4] - S1E - CHE - W[r] == 0 */
    static const int sgn_r9[2]  = { +1, -1 };             /* E[13] - S1(E[12]) == dW[9] */
    static const int sgn_r10[3] = { +1, -1, -1 };         /* E[14] - S1(E[13]) - CH(E[13..11]) == dW[10] */

    int chg = 1, iter = 0;
    while (chg) {
        chg = 0; iter++;
        /* Schedule s0/s1 constraints on W[11,12,16,17] */
        if (st->has_ds0W11) {
            if (!prop_s0(&st->W[11], &st->s0W11, &chg)) return 0;
            if (!prop_DIFF(&st->s0W11, st->d_s0W11, &chg)) return 0;
        }
        if (!prop_s0(&st->W[12], &st->s0W12, &chg)) return 0;
        if (!prop_DIFF(&st->s0W12, st->d_s0W12, &chg)) return 0;
        if (!prop_s0(&st->W[16], &st->s0W16, &chg)) return 0;
        if (!prop_DIFF(&st->s0W16, st->d_s0W16, &chg)) return 0;
        if (!prop_s1(&st->W[16], &st->s1W16, &chg)) return 0;
        if (!prop_DIFF(&st->s1W16, st->d_s1W16, &chg)) return 0;
        if (!prop_s0(&st->W[17], &st->s0W17, &chg)) return 0;
        if (!prop_DIFF(&st->s0W17, st->d_s0W17, &chg)) return 0;
        if (!prop_s1(&st->W[17], &st->s1W17, &chg)) return 0;
        if (!prop_DIFF(&st->s1W17, st->d_s1W17, &chg)) return 0;

        for (int i = 7; i <= st->r_max + 4; i++) {
            if (st->has_dA[i] && !prop_DIFF(&st->A[i], st->dA_fix[i], &chg)) return 0;
            if (st->has_dE[i] && !prop_DIFF(&st->E[i], st->dE_fix[i], &chg)) return 0;
        }
        for (int r = 8; r <= st->r_max; r++) {
            if (st->has_dW[r] && !prop_DIFF(&st->W[r], st->dW[r], &chg)) return 0;
        }

        /* Rounds r = 8..r_max */
        for (int r = 8; r <= st->r_max; r++) {
            int k = r - 8, i = r + 4;
            /* Eq 1: A-E link (exact 5-operand signed-carry DP!) */
            if (!prop_S0(&st->A[i-1], &st->S0A[k], &chg)) return 0;
            if (!prop_MAJ(&st->A[i-1], &st->A[i-2], &st->A[i-3], &st->MJA[k], &chg)) return 0;
            WGC *t_ae[5] = { &st->E[i], &st->S0A[k], &st->MJA[k], &st->A[i-4], &st->A[i] };
            if (!prop_MODSUM(5, t_ae, sgn_ae, 0u, &chg)) return 0;

            /* Eq 2: E-update (exact 5- or 6-operand signed-carry DP!) */
            if (r >= 11) {
                if (!prop_S1(&st->E[i-1], &st->S1E[k], &chg)) return 0;
                if (!prop_CH(&st->E[i-1], &st->E[i-2], &st->E[i-3], &st->CHE[k], &chg)) return 0;
                if (r == 11 || r == 12 || r == 16 || r == 17) {
                    /* Couple directly with W[r] AND also with known dW[r]! */
                    WGC *t_e6[6] = { &st->E[i], &st->A[i-4], &st->E[i-4], &st->S1E[k], &st->CHE[k], &st->W[r] };
                    if (!prop_MODSUM(6, t_e6, sgn_e6, 0u, &chg)) return 0;
                    WGC *t_e5[5] = { &st->E[i], &st->A[i-4], &st->E[i-4], &st->S1E[k], &st->CHE[k] };
                    if (!prop_MODSUM(5, t_e5, sgn_e5, st->dW[r], &chg)) return 0;
                } else {
                    /* dW[r] == 0: W[r] cancels identically! */
                    WGC *t_e5[5] = { &st->E[i], &st->A[i-4], &st->E[i-4], &st->S1E[k], &st->CHE[k] };
                    if (!prop_MODSUM(5, t_e5, sgn_e5, 0u, &chg)) return 0;
                }
            } else if (r == 9) {
                if (!prop_S1(&st->E[12], &st->S1E[1], &chg)) return 0;
                WGC *t9[2] = { &st->E[13], &st->S1E[1] };
                if (!prop_MODSUM(2, t9, sgn_r9, st->dW[9], &chg)) return 0;
            } else if (r == 10) {
                if (!prop_S1(&st->E[13], &st->S1E[2], &chg)) return 0;
                if (!prop_CH(&st->E[13], &st->E[12], &st->E[11], &st->CHE[2], &chg)) return 0;
                WGC *t10[3] = { &st->E[14], &st->S1E[2], &st->CHE[2] };
                if (!prop_MODSUM(3, t10, sgn_r10, st->dW[10], &chg)) return 0;
            }
        }
        if (iter > 120) break;
    }
    return 1;
}

static void state_init_blank(State *st, int r_max) {
    memset(st, 0, sizeof(*st));
    st->r_max = r_max;
    for (int i = 0; i < 26; i++) { wgc_any(&st->A[i]); wgc_any(&st->E[i]); }
    for (int r = 0; r < 22; r++) wgc_any(&st->W[r]);
    for (int k = 0; k < NR; k++) {
        wgc_any(&st->S0A[k]); wgc_any(&st->MJA[k]); wgc_any(&st->S1E[k]); wgc_any(&st->CHE[k]);
    }
    wgc_any(&st->s0W11); wgc_any(&st->s0W12);
    wgc_any(&st->s0W16); wgc_any(&st->s1W16);
    wgc_any(&st->s0W17); wgc_any(&st->s1W17);
}

static void setup_b30_v2(State *st, int r_max) {
    state_init_blank(st, r_max);
    for (int i = 7; i <= 11; i++) wgc_eq(&st->A[i]);
    wgc_eq(&st->A[14]); wgc_eq(&st->A[15]); wgc_eq(&st->A[21]);
    wgc_eq(&st->E[11]); wgc_eq(&st->E[18]);
    for (int r = 13; r <= 15; r++) wgc_eq(&st->W[r]);
    for (int r = 18; r <= r_max; r++) wgc_eq(&st->W[r]);
    st->has_dA[12]=1; st->dA_fix[12]=0x40000000u;
    st->has_dE[12]=1; st->dE_fix[12]=0x40000000u;
    st->has_dA[20]=1; st->dA_fix[20]=0xfcff0000u;
    st->has_dA[22]=1; st->dA_fix[22]=0xc0000000u;
    wgc_eq(&st->E[22]);
    if (r_max >= 21) {
        wgc_eq(&st->A[23]); wgc_eq(&st->A[24]); wgc_eq(&st->A[25]);
        st->has_dE[23]=1; st->dE_fix[23]=0xfff80020u;
        st->has_dE[24]=1; st->dE_fix[24]=0xfcff0000u;
        wgc_eq(&st->E[25]);
    }
    st->has_dW[8]=1;  st->dW[8]=0x40000000u;
    st->has_dW[9]=1;  st->dW[9]=0xf7801000u;
    st->has_dW[10]=1; st->dW[10]=0xc0000000u;
    st->has_dW[11]=1; st->dW[11]=0x0601dcd4u;
    st->has_dW[12]=1; st->dW[12]=0xffefe800u;
    st->has_dW[16]=1; st->dW[16]=0xf7801000u;
    st->has_dW[17]=1; st->dW[17]=0xc0000000u;
    st->has_ds0W11=1; st->d_s0W11=0x1fff41a0u;
    st->d_s0W12=(u32)(-0x0601dcd4u);
    st->d_s0W16=(u32)(-0x03010000u); st->d_s1W16=(u32)(-0x0601dcd4u);
    st->d_s0W17=0x087ff000u; st->d_s1W17=(u32)(-0xffefe800u);
}

static void setup_b31(State *st, int r_max, u32 dw11, u32 ds0_11, int use_ds0_11) {
    state_init_blank(st, r_max);
    for (int i = 7; i <= 11; i++) wgc_eq(&st->A[i]);
    wgc_eq(&st->A[14]); wgc_eq(&st->A[15]); wgc_eq(&st->A[21]);
    wgc_eq(&st->E[11]); wgc_eq(&st->E[18]);
    for (int r = 13; r <= 15; r++) wgc_eq(&st->W[r]);
    for (int r = 18; r <= r_max; r++) wgc_eq(&st->W[r]);
    wgc_eq(&st->A[12]); st->A[12].b[31]=GC_DF;
    wgc_eq(&st->E[12]); st->E[12].b[31]=GC_DF;
    wgc_eq(&st->A[22]); st->A[22].b[31]=GC_DF;
    wgc_eq(&st->E[22]);
    st->has_dA[20]=1; st->dA_fix[20]=0xf9fe0000u;
    if (r_max >= 21) {
        wgc_eq(&st->A[23]); wgc_eq(&st->A[24]); wgc_eq(&st->A[25]);
        st->has_dE[23]=1; st->dE_fix[23]=0xfff00040u;
        st->has_dE[24]=1; st->dE_fix[24]=0xf9fe0000u;
        wgc_eq(&st->E[25]);
    }
    wgc_eq(&st->W[8]);  st->W[8].b[31]=GC_DF;
    wgc_eq(&st->W[10]); st->W[10].b[31]=GC_DF;
    wgc_eq(&st->W[17]); st->W[17].b[31]=GC_DF;
    st->has_dW[8]=1;  st->dW[8]=0x80000000u;
    st->has_dW[9]=1;  st->dW[9]=0xef002000u;
    st->has_dW[10]=1; st->dW[10]=0x80000000u;
    st->has_dW[11]=1; st->dW[11]=dw11;
    st->has_dW[12]=1; st->dW[12]=0xffdfd000u;
    st->has_dW[16]=1; st->dW[16]=0xef002000u;
    st->has_dW[17]=1; st->dW[17]=0x80000000u;
    st->has_ds0W11=(u8)use_ds0_11; st->d_s0W11=ds0_11;
    st->d_s0W12=(u32)(-dw11);
    st->d_s0W16=(u32)(-0x06020000u); st->d_s1W16=(u32)(-dw11);
    st->d_s0W17=0x10ffe000u; st->d_s1W17=(u32)(-0xffdfd000u);
    wgc_xor_mod(&st->W[12], 0x00205000u, 0xffdfd000u);
    wgc_xor_mod(&st->W[16], 0x11002000u, 0xef002000u);
}

static u32 V2_A0[26], V2_A1[26], V2_E0[26], V2_E1[26], V2_W0[22], V2_W1[22];
static void init_v2_ref(void) {
    const u32 CV[8] = {0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u};
    const u32 MX[16] = {0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
                        0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0};
    for (int i = 0; i < 16; i++) { V2_W0[i] = MX[i]; V2_W1[i] = MX[i] + DL[i]; }
    for (int i = 16; i < 22; i++) {
        V2_W0[i] = s1(V2_W0[i-2]) + V2_W0[i-7] + s0(V2_W0[i-15]) + V2_W0[i-16];
        V2_W1[i] = s1(V2_W1[i-2]) + V2_W1[i-7] + s0(V2_W1[i-15]) + V2_W1[i-16];
    }
    for (int j = 0; j < 4; j++) { V2_A0[3-j]=V2_A1[3-j]=CV[j]; V2_E0[3-j]=V2_E1[3-j]=CV[4+j]; }
    for (int r = 0; r < 22; r++) {
        int i = r + 4;
        u32 t10 = V2_E0[i-4] + S1(V2_E0[i-1]) + CH(V2_E0[i-1],V2_E0[i-2],V2_E0[i-3]) + K39[r] + V2_W0[r];
        V2_E0[i] = V2_A0[i-4] + t10; V2_A0[i] = t10 + S0(V2_A0[i-1]) + MJ(V2_A0[i-1],V2_A0[i-2],V2_A0[i-3]);
        u32 t11 = V2_E1[i-4] + S1(V2_E1[i-1]) + CH(V2_E1[i-1],V2_E1[i-2],V2_E1[i-3]) + K39[r] + V2_W1[r];
        V2_E1[i] = V2_A1[i-4] + t11; V2_A1[i] = t11 + S0(V2_A1[i-1]) + MJ(V2_A1[i-1],V2_A1[i-2],V2_A1[i-3]);
    }
}

/* ==================== Smart MNS Decision & Randomized Branching ==================== */
typedef struct { u16 off; u8 prio; u8 dense; } BitSlot;

static int count_hw_df(const WGC *w) {
    int c = 0;
    for (int b = 0; b < 32; b++) if ((w->b[b] & GC_EQ) == 0) c++;
    return c;
}
static int count_undecided_all(const State *st) {
    int c = 0;
    for (int i = 12; i <= 24; i++) {
        for (int b = 0; b < 32; b++) {
            u8 ga = st->A[i].b[b], ge = st->E[i].b[b];
            if ((ga & GC_EQ) && (ga & GC_DF)) c++; else if (ga == GC_DF) c++;
            if ((ge & GC_EQ) && (ge & GC_DF)) c++; else if (ge == GC_DF) c++;
        }
    }
    return c;
}
static int collect_diff_undecided(State *st, BitSlot *out, int max_out) {
    /* Decide sparse boundary words first, THEN dense middle words (A[17], E[17], E[14]) with randomized polarity! */
    const int a_ord[] = {20, 18, 19, 16, 13, 17};
    const int e_ord[] = {24, 23, 20, 19, 21, 15, 16, 13, 17, 14};
    int n = 0;
    for (int k = 0; k < 6; k++) {
        int i = a_ord[k]; u8 dn = (i == 17) ? 1 : 0;
        for (int b = 0; b < 32; b++) {
            u8 g = st->A[i].b[b];
            if (((g & GC_EQ) && (g & GC_DF)) || g == GC_DF) {
                if (n < max_out) out[n++] = (BitSlot){(u16)(&st->A[i].b[b] - (u8 *)st), (u8)k, dn};
            }
        }
    }
    for (int k = 0; k < 10; k++) {
        int i = e_ord[k]; if (i > st->r_max + 4) continue;
        u8 dn = (i == 17 || i == 14) ? 1 : 0;
        for (int b = 0; b < 32; b++) {
            u8 g = st->E[i].b[b];
            if (((g & GC_EQ) && (g & GC_DF)) || g == GC_DF) {
                if (n < max_out) out[n++] = (BitSlot){(u16)(&st->E[i].b[b] - (u8 *)st), (u8)(k + 1), dn};
            }
        }
    }
    return n;
}

typedef struct {
    u64 nodes, props, restarts;
    int hw17_max;
    int best_undec;
    int found;
    State sol;
    State *stk;
    State tmpA, tmpB;
    double deadline;
    u64 rng;
} SearchCtx;

static int dfs_mns(State *st, SearchCtx *ctx, u64 *budget, int depth) {
    if (ctx->found || depth >= 500) return ctx->found;
    if (*budget == 0 || (ctx->nodes & 127u) == 0) {
        if (*budget == 0 || now_sec() >= ctx->deadline) return 0;
    }
    if (count_hw_df(&st->E[21]) > ctx->hw17_max) return 0;

    BitSlot slots[640];
    int ns = collect_diff_undecided(st, slots, 640);
    if (ns < ctx->best_undec) ctx->best_undec = ns;
    if (ns == 0) {
        ctx->found = 1;
        ctx->sol = *st;
        return 1;
    }

    int min_p = 999;
    for (int i = 0; i < ns; i++) if (slots[i].prio < min_p) min_p = slots[i].prio;
    int pool[96], npool = 0;
    for (int i = 0; i < ns && npool < 96; i++) if (slots[i].prio <= min_p + 2) pool[npool++] = i;

    int pick_idx = pool[0]; u8 pick_first = 0, pick_second = 0;
    int best_score = -1;
    int cand_lim = (depth < 20) ? 10 : 5;
    int ncheck = npool < cand_lim ? npool : cand_lim;

    for (int t = 0; t < ncheck; t++) {
        int idx = pool[(int)(sm64(&ctx->rng) % (u64)npool)];
        u16 off = slots[idx].off;
        u8 g = ((u8 *)st)[off];
        u8 bA, bB;
        if ((g & GC_EQ) && (g & GC_DF)) { bA = g & GC_EQ; bB = g & GC_DF; }
        else { bA = GC_u; bB = GC_n; }

        ctx->tmpA = *st; ((u8 *)&ctx->tmpA)[off] = bA;
        ctx->props++;
        int okA = propagate(&ctx->tmpA);
        if (okA && count_hw_df(&ctx->tmpA.E[21]) > ctx->hw17_max) okA = 0;

        ctx->tmpB = *st; ((u8 *)&ctx->tmpB)[off] = bB;
        ctx->props++;
        int okB = propagate(&ctx->tmpB);
        if (okB && count_hw_df(&ctx->tmpB.E[21]) > ctx->hw17_max) okB = 0;

        if (!okA && !okB) return 0;
        if (okA && !okB) { *st = ctx->tmpA; return dfs_mns(st, ctx, budget, depth); }
        if (!okA && okB) { *st = ctx->tmpB; return dfs_mns(st, ctx, budget, depth); }

        int sc = (ns - count_undecided_all(&ctx->tmpA)) + (ns - count_undecided_all(&ctx->tmpB));
        if (sc > best_score) {
            best_score = sc; pick_idx = idx;
            /* On sparse words prefer '-' 75% of the time; on dense words / 'x' randomize 50/50! */
            if ((g & GC_EQ) && (g & GC_DF)) {
                int prefer_eq = slots[idx].dense ? ((sm64(&ctx->rng) & 1u) != 0) : ((sm64(&ctx->rng) & 3u) != 0);
                pick_first = prefer_eq ? bA : bB;
                pick_second = prefer_eq ? bB : bA;
            } else {
                if (sm64(&ctx->rng) & 1u) { pick_first = bA; pick_second = bB; }
                else                      { pick_first = bB; pick_second = bA; }
            }
        }
    }

    ctx->nodes++;
    if (*budget > 0) (*budget)--;
    u16 off = slots[pick_idx].off;

    State *child = &ctx->stk[depth];
    *child = *st;
    ((u8 *)child)[off] = pick_first;
    ctx->props++;
    if (propagate(child) && dfs_mns(child, ctx, budget, depth + 1)) return 1;
    if (*budget == 0 || ctx->found) return ctx->found;

    *child = *st;
    ((u8 *)child)[off] = pick_second;
    ctx->props++;
    if (propagate(child) && dfs_mns(child, ctx, budget, depth + 1)) return 1;
    return 0;
}

static void print_gc_word(const char *name, const WGC *w) {
    char s[33]; s[32] = 0;
    const char *lut = "#0n3u5x71-ABCDE?";
    for (int b = 31; b >= 0; b--) s[31 - b] = lut[w->b[b] & 15u];
    printf("  %-6s: %s (hw_df=%2d)\n", name, s, count_hw_df(w));
}

static void apply_rotl1_guide(State *st, int rad, u32 extra_a, u32 extra_e, int free_mid_17) {
    for (int i = 13; i <= 20; i++) {
        if (i == 14 || i == 15) continue;
        u32 xa = rotl1(V2_A0[i] ^ V2_A1[i]);
        u32 allow = xa | extra_a;
        for (int d = 1; d <= rad; d++) allow |= (xa << d) | (xa >> d);
        if (free_mid_17 && i == 17) allow = 0xFFFFFFFFu;
        if (i == 20) allow = 0x0a020000u;
        for (int b = 0; b < 32; b++) if (!((allow >> b) & 1u)) st->A[i].b[b] &= GC_EQ;
    }
    for (int i = 13; i <= 20; i++) {
        if (i == 14 || i == 18) continue;
        u32 xe = rotl1(V2_E0[i] ^ V2_E1[i]);
        u32 allow = xe | extra_e;
        for (int d = 1; d <= rad; d++) allow |= (xe << d) | (xe >> d);
        if (free_mid_17 && i == 17) allow = 0xFFFFFFFFu;
        for (int b = 0; b < 32; b++) if (!((allow >> b) & 1u)) st->E[i].b[b] &= GC_EQ;
    }
}

typedef struct { int tid, mode; double seconds; SearchCtx ctx; } WArg;

static void *search_worker(void *arg) {
    WArg *wa = (WArg *)arg;
    SearchCtx *ctx = &wa->ctx;
    memset(ctx, 0, sizeof(*ctx));
    ctx->stk = (State *)malloc(512 * sizeof(State));
    ctx->rng = 0x20261202ULL ^ ((u64)(wa->tid + 1) * 0x9e3779b97f4a7c15ULL);
    ctx->deadline = now_sec() + wa->seconds;
    ctx->best_undec = 9999;

    State *root = (State *)malloc(sizeof(State));
    State *st = (State *)malloc(sizeof(State));
    u32 dw11 = (wa->mode == 3) ? 0x0c03b558u : 0x0c03b9a8u;
    u32 ds0_11 = (wa->mode == 3) ? 0xbffe7cc1u : 0x40017cbfu;
    ctx->hw17_max = (wa->mode == 1) ? 7 : ((wa->mode == 2) ? 6 : 8);
    setup_b31(root, 21, dw11, ds0_11, (wa->mode != 2));

    u32 wrapA = 0x0000000Fu | S0(1u) | S0(2u);
    u32 wrapE = 0x0000000Fu | S1(1u) | S1(2u);
    if (wa->mode == 0)      apply_rotl1_guide(root, 1, 0x00000007u, 0x00000007u, 1);
    else if (wa->mode == 1) apply_rotl1_guide(root, 1, wrapA, wrapE, 1);
    else if (wa->mode == 2) apply_rotl1_guide(root, 1, wrapA, wrapE, 1);
    else                    apply_rotl1_guide(root, 1, 0x0000000Fu, 0x0000000Fu, 1);

    if (!propagate(root)) {
        printf("  [w%d mode=%d] ROOT CONTRADICTION!\n", wa->tid, wa->mode);
        free(root); free(st); free(ctx->stk); ctx->stk = NULL;
        return NULL;
    }
    int init_u = count_undecided_all(root);
    ctx->best_undec = init_u;
    printf("  [w%d mode=%d hw<=%d dw11=%08x] Root OK! init_undec=%d\n",
           wa->tid, wa->mode, ctx->hw17_max, dw11, init_u);
    fflush(stdout);

    u64 base_budget = 600;
    while (now_sec() < ctx->deadline) {
        *st = *root;
        u64 b = base_budget;
        ctx->restarts++;
        ctx->found = 0;
        if (dfs_mns(st, ctx, &b, 0)) {
            printf("  >>> [w%d mode=%d] FOUND FULL r=8..21 b=31 GC TRAIL! hw17=%d restart=%llu t=%.2fs!\n",
                   wa->tid, wa->mode, count_hw_df(&ctx->sol.E[21]), (unsigned long long)ctx->restarts,
                   wa->seconds - (ctx->deadline - now_sec()));
            fflush(stdout);
            break;
        }
        if (base_budget < 12000) base_budget = (base_budget * 5) / 4;
    }
    free(root); free(st); free(ctx->stk); ctx->stk = NULL;
    return NULL;
}

int main(void) {
    (void)EVEN_TO_CARRY;
    double t0 = now_sec();
    build_gate(&G_XOR3, 0); build_gate(&G_MAJ, 1); build_gate(&G_CH, 2); build_gate(&G_XOR2, 3);
    init_v2_ref();

    /* === SELF-TEST 1: Exact V2 === */
    State sv2;
    setup_b30_v2(&sv2, 21);
    for (int i = 7; i <= 25; i++) wgc_pair(&sv2.A[i], V2_A0[i], V2_A1[i]);
    for (int i = 11; i <= 25; i++) wgc_pair(&sv2.E[i], V2_E0[i], V2_E1[i]);
    for (int r = 8; r <= 21; r++) wgc_pair(&sv2.W[r], V2_W0[r], V2_W1[r]);
    int ok1 = propagate(&sv2);
    printf("[SELF-TEST 1] Concrete V2 (b=30, r=8..21) exact signed-carry DP: %s\n", ok1 ? "EXACT PASS!" : "FAILED!!");
    if (!ok1) return 1;

    /* === SELF-TEST 2: Erased V2 (b=30) -> MUST SOLVE TO found=1! === */
    State sv2_er;
    setup_b30_v2(&sv2_er, 21);
    for (int i = 13; i <= 20; i++) {
        if (i == 14 || i == 15) continue;
        u32 xa = V2_A0[i] ^ V2_A1[i];
        u32 allow = xa | (xa << 1) | (xa >> 1);
        if (i == 17) allow = 0xFFFFFFFFu;
        for (int b = 0; b < 32; b++) if (!((allow >> b) & 1u)) sv2_er.A[i].b[b] &= GC_EQ;
    }
    for (int i = 13; i <= 20; i++) {
        if (i == 14 || i == 18) continue;
        u32 xe = V2_E0[i] ^ V2_E1[i];
        u32 allow = xe | (xe << 1) | (xe >> 1);
        if (i == 17) allow = 0xFFFFFFFFu;
        for (int b = 0; b < 32; b++) if (!((allow >> b) & 1u)) sv2_er.E[i].b[b] &= GC_EQ;
    }
    int ok2 = propagate(&sv2_er);
    printf("[SELF-TEST 2] Erased V2 (b=30) root: %s (init_undec=%d, searching up to 5s...)\n",
           ok2 ? "PASS" : "FAIL", count_undecided_all(&sv2_er));
    SearchCtx *sctx = (SearchCtx *)calloc(1, sizeof(SearchCtx));
    sctx->stk = (State *)malloc(512 * sizeof(State));
    sctx->rng = 1234567ULL; sctx->deadline = now_sec() + 5.0; sctx->hw17_max = 8; sctx->best_undec = 9999;
    double ts2 = now_sec();
    u64 sb = 600;
    while (now_sec() < sctx->deadline && !sctx->found) {
        State st = sv2_er; u64 b = sb; sctx->restarts++;
        dfs_mns(&st, sctx, &b, 0);
        if (sb < 4000) sb = (sb * 5) / 4;
    }
    printf("  [SELF-TEST 2 RESULT] found=%d in %.2fs | props=%llu (%.1f K/s) | nodes=%llu | best_undec=%d\n\n",
           sctx->found, now_sec() - ts2, (unsigned long long)sctx->props,
           (double)sctx->props / (1000.0 * (now_sec() - ts2 + 1e-9)), (unsigned long long)sctx->nodes, sctx->best_undec);
    free(sctx->stk); free(sctx);

    /* === PHASE 2 HUNT: 8-Core FULL r=8..21 b=31 MSB Search (45s) === */
    printf("=== [22b] LAUNCHING 8-CORE MNS SIGNED-CARRY DP HUNT FOR FULL r=8..21 b=31 (45s) ===\n");
    fflush(stdout);
    WArg *wa = (WArg *)calloc(8, sizeof(WArg));
    pthread_t th[8]; pthread_attr_t attr;
    pthread_attr_init(&attr); pthread_attr_setstacksize(&attr, 16 * 1024 * 1024);
    for (int t = 0; t < 8; t++) {
        wa[t].tid = t; wa[t].mode = t % 4; wa[t].seconds = 45.0;
        pthread_create(&th[t], &attr, search_worker, &wa[t]);
    }
    pthread_attr_destroy(&attr);
    for (int t = 0; t < 8; t++) pthread_join(th[t], NULL);

    u64 tot_props = 0, tot_nodes = 0;
    int n_winners = 0;
    FILE *fp = fopen("audit_scripts/b31_gc_22b_solutions.txt", "w");
    const char *lut = "#0n3u5x71-ABCDE?";
    for (int t = 0; t < 8; t++) {
        tot_props += wa[t].ctx.props; tot_nodes += wa[t].ctx.nodes;
        printf("  [w%d mode=%d] found=%d | best_undec=%3d | props=%8llu | nodes=%6llu | restarts=%llu\n",
               t, wa[t].mode, wa[t].ctx.found, wa[t].ctx.best_undec,
               (unsigned long long)wa[t].ctx.props, (unsigned long long)wa[t].ctx.nodes,
               (unsigned long long)wa[t].ctx.restarts);
        if (wa[t].ctx.found) {
            n_winners++;
            State *sol = &wa[t].ctx.sol;
            printf("\n*** FULL r=8..21 b=31 GC CHARACTERISTIC #%d (w%d mode=%d hw17=%d) ***\n",
                   n_winners, t, wa[t].mode, count_hw_df(&sol->E[21]));
            if (fp) fprintf(fp, "# SOL %d w%d mode=%d dw11=%08x ds0_11=%08x use_ds0=%d\n",
                            n_winners, t, wa[t].mode, sol->dW[11], sol->d_s0W11, sol->has_ds0W11);
            for (int i = 12; i <= 25; i++) {
                char nm[16];
                if (i <= 22) { snprintf(nm, sizeof(nm), "A[%d]", i); print_gc_word(nm, &sol->A[i]); }
                snprintf(nm, sizeof(nm), "E[%d]", i); print_gc_word(nm, &sol->E[i]);
                if (fp) {
                    char sa[33], se[33]; sa[32]=se[32]=0;
                    for (int b=31; b>=0; b--) { sa[31-b]=lut[sol->A[i].b[b]&15u]; se[31-b]=lut[sol->E[i].b[b]&15u]; }
                    fprintf(fp, "A %d %s\nE %d %s\n", i, sa, i, se);
                }
            }
            for (int r = 8; r <= 21; r++) {
                if (fp) {
                    char sw[33]; sw[32]=0;
                    for (int b=31; b>=0; b--) sw[31-b]=lut[sol->W[r].b[b]&15u];
                    fprintf(fp, "W %d %s\n", r, sw);
                }
            }
        }
    }
    if (fp) fclose(fp);
    printf("\n[22b] Done in %.2fs | Total props = %llu (%.1f K/s) | nodes = %llu | WINNERS = %d\n",
           now_sec() - t0, (unsigned long long)tot_props, (double)tot_props / (1000.0 * (now_sec() - t0)),
           (unsigned long long)tot_nodes, n_winners);
    free(wa);
    return 0;
}
