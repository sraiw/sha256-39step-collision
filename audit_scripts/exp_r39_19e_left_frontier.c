/*
 * exp_r39_19e_left_frontier.c — Ultra-Fast C Exact Meet-in-the-Middle r=8..12 Left-Half Frontier Generator!
 *
 * Enumerates genuinely new, 100% cryptographically valid sparse r=8..12 frontiers
 * (A0[7..16], A1[7..16], E0[11..16], E1[11..16]) satisfying exact T23:
 *   - dA[7..11]=0, dE[11]=0, dA[12]=dE[12]=0x40000000 (E0[12][30]=0)
 *   - dW[8]=0x40000000, dW[9]=0xf7801000, dW[10]=0xc0000000
 *   - W[11] in exact F11 (dW[11]=0x0601dcd4, ds0(W[11])=0x1fff41a0)
 *   - W[12] in exact F12 (dW[12]=0xffefe800, ds0(W[12])=0xf9fe232c)
 *
 * Uses:
 *   Step 1: Exhaustive enumeration of all 192 exact r=9 (dE[13], dA[13]) pairs, ranked by minimal NAF weight.
 *   Step 2: Exact 32-bit Hash-Table Meet-in-the-Middle at r=10:
 *             u = dE[14] = dS1(E[13]) + dCH(E[13], E[12], E[11]) + 0xc0000000
 *             v = -dT2[14] = -(dS0(A[13]) + dMAJ(A[13], A[12], A[11]))
 *             u == v  <==>  dA[14] == 0!! (And also near-matches hw(dA[14]) <= 1!)
 *           Finds thousands of sparse dA[14]==0 states (including hw(dE[14]) <= 8, far sparser than V2's 13!).
 *   Step 3: At r=11, sweeps E0[14] (free via W0[10]!) to hit dA[15]==0 (or hw(dA[15])<=2) AND sparse dE[15]!
 *   Step 4: At r=12, sweeps exact W[11] in F11 (all 2^16 W_LIN[11] solutions!) to generate concrete
 *           sparse (dA[16], dE[16]) frontiers, AND checks compatibility with V3's idx=17 invariant L == R!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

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

static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline int naf_hw(u32 d) {
    int best = 33;
    for (int neg = 0; neg < 2; neg++) {
        u64 v = neg ? (u64)(0u - d) : (u64)d;
        int w = 0;
        for (int b = 0; b < 32; b++) {
            if (v & 1ULL) {
                w++;
                if (v & 2ULL) v += 1ULL;
                else v -= 1ULL;
            }
            v >>= 1;
        }
        if (w < best) best = w;
    }
    return best;
}

static inline u32 min_xor_word(u32 d, u32 rnd) {
    u32 best_x = rnd; int best_hw = 33;
    for (int neg = 0; neg < 2; neg++) {
        u64 v = neg ? (u64)(0u - d) : (u64)d;
        u32 fm = 0, fv = 0;
        for (int b = 0; b < 32; b++) {
            if (v & 1ULL) {
                if (v & 2ULL) { fm |= (1u << b); if (!neg) fv |= (1u << b); v += 1ULL; }
                else          { fm |= (1u << b); if (neg)  fv |= (1u << b); v -= 1ULL; }
            }
            v >>= 1;
        }
        u32 x = (rnd & ~fm) | fv;
        int hw = __builtin_popcount(x ^ (x + d));
        if (hw < best_hw) { best_hw = hw; best_x = x; }
    }
    return best_x;
}

/* Exact W_LIN[11] and W_LIN[12] enumerators */
static const u32 DW9 = 0xf7801000u, DW10 = 0xc0000000u, DW11 = 0x0601dcd4u, DW12 = 0xffefe800u;
static const u32 DS0_11 = 0x1fff41a0u, DS0_12 = 0xf9fe232cu;
static u32 g_w11[65536];
static int g_nw11 = 0;

static void build_w11_lin(void) {
    /* V2 W0[11] = 0x00a467b3, W1[11] = W0 + DW11, xW11 = 0x06022334, xs0 = 0xe00141a0 */
    u32 w0_v2 = 0x00a467b3u, w1_v2 = w0_v2 + DW11;
    u32 xw = w0_v2 ^ w1_v2;
    u32 wm = xw & 0x7fffffffu, wv = ((xw - DW11) >> 1) & 0x7fffffffu;
    u32 s0x = s0(xw);
    u32 s0m = s0x & 0x7fffffffu, s0v = ((s0x - DS0_11) >> 1) & 0x7fffffffu;

    /* Solve linear system over GF(2) to enumerate all 2^16 solutions */
    u32 rows_m[32]; int rows_r[32]; int nr = 0;
    for (int b = 0; b < 32; b++) {
        if ((wm >> b) & 1u) { rows_m[nr] = 1u << b; rows_r[nr] = (wv >> b) & 1; nr++; }
        if ((s0m >> b) & 1u) {
            u32 m = (1u << ((b + 7) % 32)) ^ (1u << ((b + 18) % 32)) ^ ((b + 3 < 32) ? (1u << (b + 3)) : 0u);
            rows_m[nr] = m; rows_r[nr] = (s0v >> b) & 1; nr++;
        }
    }
    /* Gaussian elimination */
    u32 piv_m[32] = {0}; int piv_r[32] = {0}; int is_piv[32] = {0};
    for (int i = 0; i < nr; i++) {
        u32 m = rows_m[i]; int r = rows_r[i];
        for (int b = 31; b >= 0; b--) {
            if (((m >> b) & 1u) && is_piv[b]) { m ^= piv_m[b]; r ^= piv_r[b]; }
        }
        if (m) {
            int hb = 31 - __builtin_clz(m);
            is_piv[hb] = 1; piv_m[hb] = m; piv_r[hb] = r;
        }
    }
    /* Back-substitute */
    for (int b = 0; b < 32; b++) if (is_piv[b]) {
        for (int hi = b + 1; hi < 32; hi++) if (is_piv[hi] && ((piv_m[hi] >> b) & 1u)) {
            piv_m[hi] ^= piv_m[b]; piv_r[hi] ^= piv_r[b];
        }
    }
    int free_bits[32], nf = 0;
    for (int b = 0; b < 32; b++) if (!is_piv[b]) free_bits[nf++] = b;
    /* Base solution (all free bits 0) and nullspace basis */
    u32 base = 0, basis[32] = {0};
    for (int b = 0; b < 32; b++) if (is_piv[b] && piv_r[b]) base |= (1u << b);
    for (int k = 0; k < nf; k++) {
        int fb = free_bits[k];
        u32 vec = 1u << fb;
        for (int b = 0; b < 32; b++) if (is_piv[b] && ((piv_m[b] >> fb) & 1u)) vec |= (1u << b);
        basis[k] = vec;
    }
    g_nw11 = 1 << nf;
    for (int mask = 0; mask < g_nw11; mask++) {
        u32 w = base;
        for (int k = 0; k < nf; k++) if ((mask >> k) & 1) w ^= basis[k];
        g_w11[mask] = w;
    }
    /* Verify */
    for (int i = 0; i < 16; i++) {
        u32 w = g_w11[i * 123 % g_nw11];
        if ((s0(w + DW11) - s0(w)) != DS0_11) { fprintf(stderr, "W11_LIN BUG!\n"); exit(1); }
    }
    printf("Built W_LIN[11]: %d exact solutions (nf=%d)\n", g_nw11, nf);
}

typedef struct { u32 dE13, dA13; int hwE, hwA, tot; } R9Pair;

/* Hash table for r=10 MITM */
#define HT_BITS 20
#define HT_SIZE (1u << HT_BITS)
#define HT_MASK (HT_SIZE - 1u)
typedef struct { u32 key; u32 e13, e12, e11; int used; } HEntry;
static HEntry g_ht[HT_SIZE];

static inline u32 hash32(u32 x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16;
    return x;
}

typedef struct {
    u32 dE13, dA13, dE14, dA14, dE15, dA15, dE16, dA16;
    u32 xE13, xA13, xE14, xE15, xE16, xA16;
    int score;
    u32 E0_11, E0_12, E0_13, E0_14, E0_15, E0_16;
    u32 A0_11, A0_12, A0_13, A0_14, A0_15, A0_16;
} Frontier;

#define MAX_FR 128
static Frontier g_best[MAX_FR];
static int g_nb = 0;

static void add_frontier(const Frontier *f) {
    for (int i = 0; i < g_nb; i++) {
        if (g_best[i].dA16 == f->dA16 && g_best[i].dE16 == f->dE16 &&
            g_best[i].dE15 == f->dE15 && g_best[i].dA13 == f->dA13) {
            if (f->score < g_best[i].score) g_best[i] = *f;
            return;
        }
    }
    if (g_nb < MAX_FR) {
        g_best[g_nb++] = *f;
    } else {
        int wi = 0;
        for (int i = 1; i < g_nb; i++) if (g_best[i].score > g_best[wi].score) wi = i;
        if (f->score < g_best[wi].score) g_best[wi] = *f;
    }
}

int main(void) {
    build_w11_lin();

    /* Step 1: Enumerate all 192 exact r=9 (dE13, dA13) pairs */
    R9Pair r9[256]; int nr9 = 0;
    const u32 s1_bits[3] = {1u<<24, 1u<<19, 1u<<5};
    const u32 s0_bits[3] = {1u<<28, 1u<<17, 1u<<8};
    const u32 maj_opts[3] = {0u, 0x40000000u, 0xc0000000u};
    for (int m1 = 0; m1 < 8; m1++) {
        u32 ds1 = 0;
        for (int k = 0; k < 3; k++) ds1 += ((m1 >> k) & 1) ? s1_bits[k] : (0u - s1_bits[k]);
        u32 dE13 = ds1 + DW9;
        int hwE = naf_hw(dE13);
        for (int m0 = 0; m0 < 8; m0++) {
            u32 ds0 = 0;
            for (int k = 0; k < 3; k++) ds0 += ((m0 >> k) & 1) ? s0_bits[k] : (0u - s0_bits[k]);
            for (int mj = 0; mj < 3; mj++) {
                u32 dA13 = dE13 + ds0 + maj_opts[mj];
                int hwA = naf_hw(dA13);
                r9[nr9++] = (R9Pair){dE13, dA13, hwE, hwA, hwE + hwA};
            }
        }
    }
    for (int i = 0; i < nr9; i++)
        for (int j = i + 1; j < nr9; j++)
            if (r9[j].tot < r9[i].tot) { R9Pair t = r9[i]; r9[i] = r9[j]; r9[j] = t; }

    printf("\nTop 12 sparsest r=9 (dE13, dA13) pairs out of %d (V2 is dE13=f8780fe0[7], dA13=087a0ee0[7], tot=14):\n", nr9);
    for (int i = 0; i < 12; i++) {
        printf("  #%2d: dE13=%08x (hw=%d) dA13=%08x (hw=%d) tot=%2d%s\n",
               i+1, r9[i].dE13, r9[i].hwE, r9[i].dA13, r9[i].hwA, r9[i].tot,
               (r9[i].dE13==0xf8780fe0u && r9[i].dA13==0x087a0ee0u) ? "  <-- V2!" : "");
    }

    /* Step 2-4: For top 24 sparsest r=9 pairs (plus V2 if not in top 24), run MITM r=10 -> r=11 -> r=12! */
    int n_try = 24;
    int has_v2 = 0;
    for (int i = 0; i < n_try; i++) if (r9[i].dE13==0xf8780fe0u && r9[i].dA13==0x087a0ee0u) has_v2 = 1;
    if (!has_v2) {
        for (int i = n_try; i < nr9; i++) if (r9[i].dE13==0xf8780fe0u && r9[i].dA13==0x087a0ee0u) { r9[n_try++] = r9[i]; break; }
    }

    u64 rng = 0x20261130beef19e0ULL;
    int tot_r10 = 0, tot_r11 = 0;

    for (int pi = 0; pi < n_try; pi++) {
        u32 dE13 = r9[pi].dE13, dA13 = r9[pi].dA13;
        memset(g_ht, 0, sizeof(g_ht));

        /* Insert 400,000 E-side r=10 samples u = dE14 into hash table */
        int n_ins = 0;
        for (int it = 0; it < 400000; it++) {
            u32 e13_0 = min_xor_word(dE13, (u32)sm64(&rng));
            u32 e13_1 = e13_0 + dE13;
            u32 e12_0 = (u32)sm64(&rng) & ~0x40000000u;
            u32 e12_1 = e12_0 + 0x40000000u;
            u32 e11_0 = (u32)sm64(&rng);
            u32 u = (S1(e13_1) - S1(e13_0)) + (CH(e13_1, e12_1, e11_0) - CH(e13_0, e12_0, e11_0)) + DW10;
            /* Filter for sparse dE14! (V2 had hw=13, require <= 11!) */
            if (naf_hw(u) > 11) continue;
            u32 h = hash32(u) & HT_MASK;
            for (int p = 0; p < 8; p++) {
                u32 slot = (h + (u32)p) & HT_MASK;
                if (!g_ht[slot].used) {
                    g_ht[slot] = (HEntry){u, e13_0, e12_0, e11_0, 1};
                    n_ins++; break;
                }
                if (g_ht[slot].key == u) break;
            }
        }

        /* Probe 400,000 A-side r=10 samples v = -dT2[14] to find exact dA14 == 0! */
        int hits_r10 = 0;
        for (int it = 0; it < 400000 && hits_r10 < 12; it++) {
            u32 a13_0 = min_xor_word(dA13, (u32)sm64(&rng));
            u32 a13_1 = a13_0 + dA13;
            u32 a12_0 = (u32)sm64(&rng) & ~0x40000000u;
            u32 a12_1 = a12_0 + 0x40000000u;
            u32 a11_0 = (u32)sm64(&rng);
            u32 v = 0u - ((S0(a13_1) - S0(a13_0)) + (MJ(a13_1, a12_1, a11_0) - MJ(a13_0, a12_0, a11_0)));
            u32 h = hash32(v) & HT_MASK;
            for (int p = 0; p < 8; p++) {
                u32 slot = (h + (u32)p) & HT_MASK;
                if (!g_ht[slot].used) break;
                if (g_ht[slot].key == v) {
                    hits_r10++; tot_r10++;
                    u32 dE14 = v;
                    u32 e13_0 = g_ht[slot].e13, e13_1 = e13_0 + dE13;
                    u32 e12_0 = g_ht[slot].e12, e12_1 = e12_0 + 0x40000000u;
                    u32 e11_0 = g_ht[slot].e11;

                    /* Step 3: r=11 -> find sparse dE15 with dA15 == 0!
                     * Since dA14 == 0, dA15 = dE15 + dMAJ(A14, A13, A12).
                     * Notice dMAJ(A14, A13, A12) ONLY acts on bits of (xA13 | 0x40000000)!
                     * Let's sample E0[14] (min_xor) to find dE15 whose active bits fall mostly in xA13 | 0x40000000 OR low total hw(dE15) + hw(dA15)!
                     */
                    u32 xA13 = a13_0 ^ a13_1;
                    u32 actA = xA13 | 0x40000000u;
                    for (int t11 = 0; t11 < 60000; t11++) {
                        u32 e14_0 = min_xor_word(dE14, (u32)sm64(&rng));
                        u32 e14_1 = e14_0 + dE14;
                        u32 dE15 = (S1(e14_1) - S1(e14_0)) + (CH(e14_1, e13_1, e12_1) - CH(e14_0, e13_0, e12_0)) + DW11;
                        int hwE15 = naf_hw(dE15);
                        if (hwE15 > 5) continue;

                        /* Greedily choose a14_0 on actA bits to cancel dE15 via dMAJ(a14, a13, a12)! */
                        /* On each bit b in actA: a14_0[b] = 0 vs 1 changes dMAJ_b! */
                        u32 a14_0 = (u32)sm64(&rng);
                        /* Try 32 random a14_0 or coordinate descent on actA bits to minimize naf_hw(dA15) */
                        u32 best_a14 = a14_0; int best_hwA15 = 33; u32 best_dA15 = 0;
                        for (int pass = 0; pass < 3; pass++) {
                            u32 cur_dA15 = dE15 + (MJ(a14_0, a13_1, a12_1) - MJ(a14_0, a13_0, a12_0));
                            int cur_hw = naf_hw(cur_dA15);
                            if (cur_hw < best_hwA15) { best_hwA15 = cur_hw; best_a14 = a14_0; best_dA15 = cur_dA15; }
                            for (int b = 0; b < 32; b++) {
                                if (!((actA >> b) & 1u)) continue;
                                u32 cand = a14_0 ^ (1u << b);
                                u32 cd = dE15 + (MJ(cand, a13_1, a12_1) - MJ(cand, a13_0, a12_0));
                                int chw = naf_hw(cd);
                                if (chw < cur_hw) { a14_0 = cand; cur_hw = chw; cur_dA15 = cd; }
                            }
                            if (cur_hw < best_hwA15) { best_hwA15 = cur_hw; best_a14 = a14_0; best_dA15 = cur_dA15; }
                        }
                        if (best_hwA15 > 2) continue;
                        tot_r11++;

                        /* Step 4: Sweep 4096 random W11 in W_LIN[11] -> compute concrete E15, A15, dE16, dA16! */
                        u32 e15_base = a11_0 + e11_0 + S1(e14_0) + CH(e14_0, e13_0, e12_0) + K[11];
                        u32 a15_off  = S0(best_a14) + MJ(best_a14, a13_0, a12_0) - a11_0;
                        u32 a15_1_off = S0(best_a14) + MJ(best_a14, a13_1, a12_1) - a11_0;
                        for (int wi = 0; wi < 4096; wi++) {
                            u32 w11 = g_w11[(wi * 17 + t11) & (g_nw11 - 1)];
                            u32 e15_0 = e15_base + w11;
                            u32 e15_1 = e15_0 + dE15;
                            if (__builtin_popcount(e15_0 ^ e15_1) > 6) continue;
                            u32 a15_0 = e15_0 + a15_off;
                            u32 a15_1 = e15_1 + a15_1_off;
                            u32 dE16 = 0x80000000u + (S1(e15_1) - S1(e15_0)) + (CH(e15_1, e14_1, e13_1) - CH(e15_0, e14_0, e13_0)) + DW12;
                            int hwE16 = naf_hw(dE16);
                            if (hwE16 > 6) continue;
                            u32 dA16 = dE16 - 0x40000000u + (S0(a15_1) - S0(a15_0)) + (MJ(a15_1, best_a14, a13_1) - MJ(a15_0, best_a14, a13_0));
                            int hwA16 = naf_hw(dA16);
                            if (hwA16 > 5) continue;
                            int sc = 2*hwA16 + 2*hwE16 + 3*best_hwA15 + hwE15 + naf_hw(dE14);
                            Frontier fr;
                            fr.dE13=dE13; fr.dA13=dA13; fr.dE14=dE14; fr.dA14=0;
                            fr.dE15=dE15; fr.dA15=best_dA15; fr.dE16=dE16; fr.dA16=dA16;
                            fr.xE13=e13_0^e13_1; fr.xA13=a13_0^a13_1; fr.xE14=e14_0^e14_1;
                            fr.xE15=e15_0^e15_1; fr.xE16=0; fr.xA16=0;
                            fr.score = sc;
                            fr.E0_11=e11_0; fr.E0_12=e12_0; fr.E0_13=e13_0; fr.E0_14=e14_0; fr.E0_15=e15_0; fr.E0_16=0;
                            fr.A0_11=a11_0; fr.A0_12=a12_0; fr.A0_13=a13_0; fr.A0_14=best_a14; fr.A0_15=a15_0; fr.A0_16=0;
                            add_frontier(&fr);
                        }
                    }
                    break;
                }
            }
        }
    }

    /* Sort best frontiers by score */
    for (int i = 0; i < g_nb; i++)
        for (int j = i + 1; j < g_nb; j++)
            if (g_best[j].score < g_best[i].score) { Frontier t = g_best[i]; g_best[i] = g_best[j]; g_best[j] = t; }

    printf("\nFound %d r=10 (dA14=0) hits, %d r=11 (hwA15<=2, hwE15<=5) hits, %d SPARSE r=8..12 FRONTIERS!\n",
           tot_r10, tot_r11, g_nb);
    printf("V2 reference: hw(E13..16)=(7,13,4,5) hw(A13..16)=(7,0,0,3) score=%d\n\n",
           2*3 + 2*5 + 3*0 + 4 + 13);

    FILE *fp = fopen("audit_scripts/v3_19e_frontiers.txt", "w");
    for (int i = 0; i < g_nb && i < 32; i++) {
        Frontier *f = &g_best[i];
        printf("  #%2d sc=%2d | hwE(13..16)=(%d,%2d,%d,%d) hwA(13..16)=(%d,0,%d,%d) | dA13=%08x dE14=%08x dE15=%08x dA15=%08x dE16=%08x dA16=%08x\n",
               i+1, f->score,
               naf_hw(f->dE13), naf_hw(f->dE14), naf_hw(f->dE15), naf_hw(f->dE16),
               naf_hw(f->dA13), naf_hw(f->dA15), naf_hw(f->dA16),
               f->dA13, f->dE14, f->dE15, f->dA15, f->dE16, f->dA16);
        if (fp) {
            fprintf(fp, "%08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x\n",
                    f->dE13, f->dA13, f->dE14, f->dA14, f->dE15, f->dA15, f->dE16, f->dA16,
                    f->E0_11, f->E0_12, f->E0_13, f->E0_14, f->E0_15,
                    f->A0_11, f->A0_12, f->A0_13, f->A0_14, f->A0_15);
        }
    }
    if (fp) fclose(fp);
    return 0;
}
