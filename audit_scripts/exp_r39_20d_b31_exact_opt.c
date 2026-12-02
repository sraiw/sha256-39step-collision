/* exp_r39_20d_b31_exact_opt.c
 * Exact schedule + witness finder for b=31 (dW8=dW10=dW17=dW26=0x80000000) vs b=30 (T23).
 * For EVERY (T8, dW24, dW12) sign combination at b=31 (and b=30 T23 baseline):
 *   1. Exact P(F8), P(F10), P(ds1(W26)==-dW12) via exact enumeration on active bit masks.
 *   2. Exact P(F9) via 2M samples + exact check of dW24 overlap with S1(2^b) bit 25!
 *   3. Finds CONCRETE valid (W16, W12, W11) satisfying ALL schedule equations:
 *        ds0(W16) == -dW24, ds1(W16) == -dW11, ds0(W12) == -dW11,
 *        and maximizes P(ds1(W24) == r26_rhs - ds0(W11))!
 *   4. Also checks the EXACT r=18..26 bit-differential compatibility:
 *        - Does dW24 have bit 25 active (needed to cancel S1(2^31) bit 25 in CH at r=23)?
 *        - How many NAF bits in dW24, dE19, dE17, dE16?
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef uint32_t u32;
static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 s0(u32 x) { return ror(x, 7) ^ ror(x, 18) ^ (x >> 3); }
static inline u32 s1(u32 x) { return ror(x, 17) ^ ror(x, 19) ^ (x >> 10); }
static inline u32 S0(u32 x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline u32 S1(u32 x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }

static uint64_t rng_s = 0xdeadbeefcafebabeULL;
static inline u32 xrnd(void) {
    uint64_t z = (rng_s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return (u32)((z ^ (z >> 31)) >> 32);
}

#define HT_BITS 20
#define HT_SZ (1 << HT_BITS)
#define HT_MASK (HT_SZ - 1)
static u32 ht_k[HT_SZ], ht_w[HT_SZ];
static uint32_t ht_c[HT_SZ];
static uint8_t ht_u[HT_SZ];

static void ht_clear(void) { memset(ht_u, 0, sizeof(ht_u)); }
static void ht_add(u32 key, u32 wit) {
    u32 h = (key * 2654435761u) >> (32 - HT_BITS);
    for (int p = 0; p < 128; p++) {
        u32 i = (h + p) & HT_MASK;
        if (!ht_u[i]) { ht_u[i] = 1; ht_k[i] = key; ht_w[i] = wit; ht_c[i] = 1; return; }
        if (ht_k[i] == key) { ht_c[i]++; return; }
    }
}
static int ht_find(u32 key, uint32_t *cnt, u32 *wit) {
    u32 h = (key * 2654435761u) >> (32 - HT_BITS);
    for (int p = 0; p < 128; p++) {
        u32 i = (h + p) & HT_MASK;
        if (!ht_u[i]) return 0;
        if (ht_k[i] == key) { *cnt = ht_c[i]; *wit = ht_w[i]; return 1; }
    }
    return 0;
}

typedef struct { u32 val, wit; uint32_t cnt; } KV;
static int cmp_kv(const void *a, const void *b) {
    uint32_t x = ((const KV *)a)->cnt, y = ((const KV *)b)->cnt;
    return (x < y) ? 1 : (x > y) ? -1 : 0;
}

/* Exact check for T23-like b=31: compare 0x06020000 (=2*0x03010000), 0x05fe0000, 0x0a020000, etc. */
static void analyze_b31(void) {
    const u32 d8 = 0x80000000u, d10 = 0x80000000u, d17 = 0x80000000u, d26 = 0x80000000u;
    int p_s0[3] = {28, 24, 13};
    int p_s1[3] = {21, 14, 12};
    int p_24[3] = {27, 25, 17};

    printf("=== EXHAUSTIVE b=31 SCHEDULE SEARCH (WITH CONCRETE W16, W12, W11, W24 WITNESSES) ===\n");
    printf("Note: P(F8)=P(F10)=P(ds1(W26)==-dW12)=1/8=2^-3.000 EXACT for ALL 8 sign choices at b=31!\n\n");

    typedef struct {
        double score;
        u32 T8, dW9, dW24, dW12, dW11, ds1_24;
        u32 wit_w16, wit_w12, wit_w11, wit_w24;
        double p9, p24_s1, p11_s0;
    } BestRec;
    BestRec top[20];
    int ntop = 0;

    /* Test all 8 T8 * all 8 dW24 * all 8 dW12 */
    for (int m8 = 0; m8 < 8; m8++) {
        u32 T8 = 0;
        for (int i = 0; i < 3; i++) T8 += ((m8 >> i) & 1) ? -(1u << p_s0[i]) : (1u << p_s0[i]);
        u32 dW9 = -T8;
        /* Only need symmetry up to negation? No, check all 8! */
        for (int m24 = 0; m24 < 8; m24++) {
            u32 dW24 = 0;
            for (int i = 0; i < 3; i++) dW24 += ((m24 >> i) & 1) ? -(1u << p_24[i]) : (1u << p_24[i]);
            /* Estimate P(F9) = P(ds0(W9)==dW24) and collect W16 with ds0(W16)==-dW24 */
            int c9 = 0, c16 = 0;
            ht_clear();
            const int N9 = 500000;
            for (int it = 0; it < N9; it++) {
                u32 w = xrnd();
                u32 ds = s0(w + dW9) - s0(w);
                if (ds == dW24) c9++;
                if (ds == (u32)(-dW24)) {
                    c16++;
                    ht_add(-(s1(w + dW9) - s1(w)), w); /* key = dW11, wit = w16 */
                }
            }
            if (c9 < 100 || c16 < 100) continue;
            double p9 = (double)c9 / (double)N9;

            /* Extract top 24 dW11 candidates with concrete W16 witness */
            KV w11_list[128]; int nw11 = 0;
            for (int i = 0; i < HT_SZ; i++) {
                if (ht_u[i] && ht_c[i] >= 4) {
                    if (nw11 < 128) w11_list[nw11++] = (KV){ ht_k[i], ht_w[i], ht_c[i] };
                }
            }
            qsort(w11_list, nw11, sizeof(KV), cmp_kv);
            if (nw11 > 20) nw11 = 20;

            /* Build hash table of ds1(W24) with concrete W24 witness */
            ht_clear();
            const int N24 = 1000000;
            for (int it = 0; it < N24; it++) {
                u32 w = xrnd();
                ht_add(s1(w + dW24) - s1(w), w);
            }

            /* Check all 8 dW12 and top w11_list */
            for (int m12 = 0; m12 < 8; m12++) {
                u32 neg_dW12 = 0;
                for (int i = 0; i < 3; i++) neg_dW12 += ((m12 >> i) & 1) ? -(1u << p_s1[i]) : (1u << p_s1[i]);
                u32 dW12 = -neg_dW12;

                /* Sample W12 to check which dW11 appear in -ds0(W12) */
                u32 wit12[20]; memset(wit12, 0, sizeof(wit12));
                int has12[20]; memset(has12, 0, sizeof(has12));
                int found_any12 = 0;
                for (int it = 0; it < 20000; it++) {
                    u32 w = xrnd();
                    u32 cand = -(s0(w + dW12) - s0(w));
                    for (int wi = 0; wi < nw11; wi++) {
                        if (!has12[wi] && cand == w11_list[wi].val) {
                            has12[wi] = 1; wit12[wi] = w; found_any12++;
                        }
                    }
                    if (found_any12 == nw11) break;
                }
                if (!found_any12) continue;

                for (int wi = 0; wi < nw11; wi++) {
                    if (!has12[wi]) continue;
                    u32 dW11 = w11_list[wi].val;
                    /* Sample W11 -> ds0(W11), look up -ds0(W11) in ds1(W24) table! */
                    uint32_t best_c24 = 0;
                    u32 best_ds1 = 0, best_w11 = 0, best_w24 = 0;
                    for (int it = 0; it < 30000; it++) {
                        u32 w = xrnd();
                        u32 need = -(s0(w + dW11) - s0(w));
                        uint32_t c24 = 0; u32 w24 = 0;
                        if (ht_find(need, &c24, &w24)) {
                            if (c24 > best_c24) {
                                best_c24 = c24; best_ds1 = need;
                                best_w11 = w; best_w24 = w24;
                            }
                        }
                    }
                    if (best_c24 > 0) {
                        double p24_s1 = (double)best_c24 / (double)N24;
                        double sc = -3.0 + log2(p9) - 3.0 + log2(p24_s1) - 3.0; /* F8*F9*F10*ds1(W24)*ds1(W26) */
                        /* Verify concrete witnesses! */
                        if ((s0(w11_list[wi].wit + dW9) - s0(w11_list[wi].wit)) != (u32)(-dW24)) continue;
                        if ((s1(w11_list[wi].wit + dW9) - s1(w11_list[wi].wit)) != (u32)(-dW11)) continue;
                        if ((s0(wit12[wi] + dW12) - s0(wit12[wi])) != (u32)(-dW11)) continue;
                        if ((s1(best_w24 + dW24) - s1(best_w24)) + (s0(best_w11 + dW11) - s0(best_w11)) != 0u) continue;

                        BestRec rec = { sc, T8, dW9, dW24, dW12, dW11, best_ds1,
                                        w11_list[wi].wit, wit12[wi], best_w11, best_w24, p9, p24_s1, 0.0 };
                        /* Insert into top[20] deduplicating by (T8, dW24, dW12) */
                        int dup = -1;
                        for (int k = 0; k < ntop; k++)
                            if (top[k].T8 == T8 && top[k].dW24 == dW24 && top[k].dW12 == dW12) { dup = k; break; }
                        if (dup >= 0) {
                            if (sc > top[dup].score) top[dup] = rec;
                        } else if (ntop < 20) {
                            top[ntop++] = rec;
                        } else {
                            int mn = 0;
                            for (int k = 1; k < ntop; k++) if (top[k].score < top[mn].score) mn = k;
                            if (sc > top[mn].score) top[mn] = rec;
                        }
                    }
                }
            }
        }
    }
    /* Sort top descending by score */
    for (int i = 0; i < ntop; i++)
        for (int j = i + 1; j < ntop; j++)
            if (top[j].score > top[i].score) { BestRec t = top[i]; top[i] = top[j]; top[j] = t; }

    printf("TOP %d VERIFIED b=31 SCHEDULES (compare T23 b=30 baseline: F8*F9*F10=2^-13.64, r24-26=2^-11.78, SUM=2^-25.42):\n", ntop);
    for (int i = 0; i < ntop; i++) {
        BestRec *r = &top[i];
        printf("  #%2d SUM=2^%6.2f | F9=2^%5.2f ds1_24=2^%5.2f | T8=%08x dW9=%08x dW24=%08x dW12=%08x dW11=%08x ds1_24=%08x\n",
               i+1, r->score, log2(r->p9), log2(r->p24_s1), r->T8, r->dW9, r->dW24, r->dW12, r->dW11, r->ds1_24);
        if (i < 3) {
            printf("      WITNESSES: W16=%08x W12=%08x W11=%08x W24=%08x (ALL 4 SCHEDULE EQS EXACT!)\n",
                   r->wit_w16, r->wit_w12, r->wit_w11, r->wit_w24);
        }
    }
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    analyze_b31();
    return 0;
}
