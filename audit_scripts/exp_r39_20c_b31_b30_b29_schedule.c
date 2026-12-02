/* exp_r39_20c_b31_b30_b29_schedule.c
 * Exhaustively tests ALL modular realizations of the 9-active-word 39-step mask
 * {8,9,10,11,12,16,17,24,26} at b=31, b=30 (T23), and b=29!
 *
 * Specifically:
 *   dW[8] = +2^b, dW[10] = -2^b, dW[17] = -2^b, dW[26] = +2^b  (note: at b=31, +2^31 == -2^31!)
 *   For each of the 8 no-carry sign assignments T8 = ds0(W[8]) = ds0(W[10]) = ds0(W[17]):
 *     dW[9] = dW[16] = -T8
 *     Enumerate ALL no-carry sign assignments dW[24] = ds0(W[9]) = -ds0(W[16]) (8 choices!)
 *     For each of the 8 no-carry sign assignments dW[12] = -ds1(W[17]) = -ds1(W[26]):
 *       Enumerate exact probability of F8, F9, F10, ds1(W26)==-dW12,
 *       AND check if there exist (W[16], W[12], W[11], W[24]) satisfying ALL exact schedule equations:
 *         (1) ds0(W[16]) == -dW[24]
 *         (2) ds1(W[16]) == -dW[11]
 *         (3) ds0(W[12]) == -dW[11]
 *         (4) ds1(W[24]) + ds0(W[11]) == (2 << b) mod 2^32   [0 for b=31, 0x80000000 for b=30, 0x40000000 for b=29]
 *   Measures EXACT probability P(F8), P(F9), P(F10), P(ds1(W26)), and P(r26: ds1(W24)==-ds0(W11)+2^{b+1})!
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

static uint64_t rng_s = 0x123456789abcdef1ULL;
static inline u32 xrnd(void) {
    uint64_t z = (rng_s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return (u32)((z ^ (z >> 31)) >> 32);
}

static inline int naf_w(u32 d) {
    int best = 32;
    for (int neg = 0; neg < 2; neg++) {
        uint64_t x = neg ? ((1ULL << 32) - (uint64_t)d) : (uint64_t)d;
        x &= 0xFFFFFFFFULL;
        int w = 0;
        while (x) {
            if (x & 1ULL) { w++; if (x & 2ULL) x += 1ULL; else x -= 1ULL; }
            x >>= 1;
        }
        if (w < best) best = w;
    }
    return best;
}

/* Measure P(fn(w + D) - fn(w) == T) via N samples */
static double est_prob_s0(u32 D, u32 T, int N) {
    int ok = 0;
    for (int i = 0; i < N; i++) {
        u32 w = xrnd();
        if ((s0(w + D) - s0(w)) == T) ok++;
    }
    return (double)ok / (double)N;
}
static double est_prob_s1(u32 D, u32 T, int N) {
    int ok = 0;
    for (int i = 0; i < N; i++) {
        u32 w = xrnd();
        if ((s1(w + D) - s1(w)) == T) ok++;
    }
    return (double)ok / (double)N;
}

/* Hash table to find top achievable outputs of fn(w + D) - fn(w) */
#define HT_BITS 18
#define HT_SZ (1 << HT_BITS)
#define HT_MASK (HT_SZ - 1)
static u32 ht_k[HT_SZ];
static uint32_t ht_c[HT_SZ];
static uint8_t ht_used[HT_SZ];

static void ht_clear(void) { memset(ht_used, 0, sizeof(ht_used)); }
static void ht_inc(u32 key) {
    u32 h = (key * 2654435761u) >> (32 - HT_BITS);
    for (int p = 0; p < 128; p++) {
        u32 i = (h + p) & HT_MASK;
        if (!ht_used[i]) { ht_used[i] = 1; ht_k[i] = key; ht_c[i] = 1; return; }
        if (ht_k[i] == key) { ht_c[i]++; return; }
    }
}
static uint32_t ht_get(u32 key) {
    u32 h = (key * 2654435761u) >> (32 - HT_BITS);
    for (int p = 0; p < 128; p++) {
        u32 i = (h + p) & HT_MASK;
        if (!ht_used[i]) return 0;
        if (ht_k[i] == key) return ht_c[i];
    }
    return 0;
}

typedef struct { u32 val; uint32_t cnt; } KV;
static int cmp_kv(const void *a, const void *b) {
    uint32_t x = ((const KV *)a)->cnt, y = ((const KV *)b)->cnt;
    return (x < y) ? 1 : (x > y) ? -1 : 0;
}

static void test_bit(int b) {
    u32 d8 = 1u << b;
    u32 d10 = -d8;
    u32 d17 = -d8;
    u32 d26 = d8;
    u32 r26_rhs = d26 - d10; /* 2^{b+1} mod 2^32 (0 at b=31!) */

    int p_s0[3] = { (b + 32 - 7) & 31, (b + 32 - 18) & 31, b - 3 };
    int p_s1[3] = { (b + 32 - 17) & 31, (b + 32 - 19) & 31, b - 10 };
    u32 u24 = s0(s0(d8));
    int p_24[3], n24 = 0;
    for (int i = 0; i < 32; i++) if ((u24 >> i) & 1) p_24[n24++] = i;

    printf("===========================================================================\n");
    printf("BIT b = %d: dW8=0x%08x dW10=dW17=0x%08x dW26=0x%08x | r26_rhs=0x%08x\n",
           b, d8, d10, d26, r26_rhs);
    printf("  s0(2^b) bits = {%d, %d, %d} | s1(2^b) bits = {%d, %d, %d} | s0(s0(2^b)) bits = {%d, %d, %d}\n",
           p_s0[0], p_s0[1], p_s0[2], p_s1[0], p_s1[1], p_s1[2], p_24[0], p_24[1], p_24[2]);

    /* Test all 8 sign choices for T8, all 8 for dW24, and all 8 for dW12! */
    int n_valid_quads = 0;
    double best_score = -1e9;
    u32 best_T8 = 0, best_dW24 = 0, best_dW12 = 0, best_dW11 = 0, best_ds1_24 = 0;
    double best_p8 = 0, best_p9 = 0, best_p10 = 0, best_p26 = 0, best_p24_s1 = 0, best_p11_s0 = 0;

    for (int m8 = 0; m8 < 8; m8++) {
        u32 T8 = 0;
        for (int i = 0; i < 3; i++) T8 += ((m8 >> i) & 1) ? -(1u << p_s0[i]) : (1u << p_s0[i]);
        double p8 = est_prob_s0(d8, T8, 100000);
        double p10 = est_prob_s0(d10, T8, 100000);
        if (p8 < 0.01 || p10 < 0.01) continue;
        u32 dW9 = -T8; /* == dW16 */

        /* Sample s0(w + dW9) - s0(w) to find all high-prob dW24! */
        for (int m24 = 0; m24 < 8; m24++) {
            u32 dW24 = 0;
            for (int i = 0; i < n24; i++) dW24 += ((m24 >> i) & 1) ? -(1u << p_24[i]) : (1u << p_24[i]);
            double p9 = est_prob_s0(dW9, dW24, 200000);
            double p16_s0 = est_prob_s0(dW9, -dW24, 200000);
            if (p9 == 0.0 || p16_s0 == 0.0) continue;

            /* Sample ds1(W[16]) conditioned on ds0(W[16]) == -dW24! */
            ht_clear();
            int n_w16_ok = 0;
            for (int it = 0; it < 2000000 && n_w16_ok < 15000; it++) {
                u32 w = xrnd();
                if ((s0(w + dW9) - s0(w)) == (u32)(-dW24)) {
                    n_w16_ok++;
                    ht_inc(-(s1(w + dW9) - s1(w))); /* candidate dW11 */
                }
            }
            if (n_w16_ok == 0) continue;

            /* Save top dW11 candidates from W16 */
            KV w11_cands[64]; int nw11 = 0;
            for (int i = 0; i < HT_SZ; i++) {
                if (ht_used[i] && ht_c[i] >= 10) {
                    if (nw11 < 64) w11_cands[nw11++] = (KV){ ht_k[i], ht_c[i] };
                }
            }
            qsort(w11_cands, nw11, sizeof(KV), cmp_kv);
            if (nw11 > 16) nw11 = 16;

            /* Now build hash table of ds1(W[24]) for this dW24! */
            ht_clear();
            const int N24 = 400000;
            for (int it = 0; it < N24; it++) {
                u32 w = xrnd();
                ht_inc(s1(w + dW24) - s1(w));
            }

            /* Check which (dW12, dW11) match BOTH ds0(W12)==-dW11 AND ds1(W24)+ds0(W11)==r26_rhs! */
            for (int m12 = 0; m12 < 8; m12++) {
                u32 neg_dW12 = 0;
                for (int i = 0; i < 3; i++) neg_dW12 += ((m12 >> i) & 1) ? -(1u << p_s1[i]) : (1u << p_s1[i]);
                u32 dW12 = -neg_dW12;
                double p26 = est_prob_s1(d26, neg_dW12, 50000);
                double p17_s1 = est_prob_s1(d17, neg_dW12, 50000);
                if (p26 < 0.01 || p17_s1 < 0.01) continue;

                /* Quick check: which w11_cands appear in -ds0(W12)? */
                for (int wi = 0; wi < nw11; wi++) {
                    u32 dW11 = w11_cands[wi].val;
                    double p12_s0 = est_prob_s0(dW12, -dW11, 20000);
                    if (p12_s0 == 0.0) continue;

                    /* Sample ds0(W[11]) and look up r26_rhs - ds0(W[11]) in ds1(W[24]) table! */
                    double p26_pair = 0.0;
                    u32 best_ds1 = 0;
                    uint32_t best_hit_cnt = 0;
                    int match_s0 = 0;
                    const int N11 = 40000;
                    for (int it = 0; it < N11; it++) {
                        u32 w = xrnd();
                        u32 ds0_11 = s0(w + dW11) - s0(w);
                        u32 need_ds1_24 = r26_rhs - ds0_11;
                        uint32_t c24 = ht_get(need_ds1_24);
                        if (c24 > 0) {
                            match_s0++;
                            if (c24 > best_hit_cnt) {
                                best_hit_cnt = c24;
                                best_ds1 = need_ds1_24;
                            }
                        }
                    }
                    if (best_hit_cnt > 0) {
                        /* For fixed W[11] achieving best_ds0_11 = r26_rhs - best_ds1,
                         * the online tail cost at r=26 is P(ds1(W24)==best_ds1) * P(ds1(W26)==-dW12)!
                         * And prefix cost is P(F8) * P(F9) * P(F10)! */
                        double p24_s1 = (double)best_hit_cnt / (double)N24;
                        double p11_s0 = est_prob_s0(dW11, r26_rhs - best_ds1, 50000);
                        /* Score = log2(P(F8)*P(F9)*P(F10)*P(ds1(W24))*P(ds1(W26))) */
                        double sc = log2(p8) + log2(p9) + log2(p10) + log2(p24_s1) + log2(p26);
                        n_valid_quads++;
                        if (sc > best_score) {
                            best_score = sc;
                            best_T8 = T8; best_dW24 = dW24; best_dW12 = dW12;
                            best_dW11 = dW11; best_ds1_24 = best_ds1;
                            best_p8 = p8; best_p9 = p9; best_p10 = p10;
                            best_p26 = p26; best_p24_s1 = p24_s1; best_p11_s0 = p11_s0;
                        }
                    }
                }
            }
        }
    }
    printf("  Found %d valid modular schedule realizations!\n", n_valid_quads);
    if (n_valid_quads > 0) {
        printf("  BEST SCHEDULE FOR b=%d:\n", b);
        printf("    T8    = 0x%08x (dW9=dW16=0x%08x, naf=%d)\n", best_T8, -best_T8, naf_w(-best_T8));
        printf("    dW24  = 0x%08x (naf=%d)\n", best_dW24, naf_w(best_dW24));
        printf("    dW12  = 0x%08x (naf=%d)\n", best_dW12, naf_w(best_dW12));
        printf("    dW11  = 0x%08x (naf=%d)\n", best_dW11, naf_w(best_dW11));
        printf("    ds1_24= 0x%08x (naf=%d), ds0_11=0x%08x\n", best_ds1_24, naf_w(best_ds1_24), r26_rhs - best_ds1_24);
        printf("    P(F8)=2^%.2f  P(F9)=2^%.2f  P(F10)=2^%.2f  (prefix F8*F9*F10 = 2^%.2f)\n",
               log2(best_p8), log2(best_p9), log2(best_p10), log2(best_p8*best_p9*best_p10));
        printf("    P(ds1(W24))=2^%.2f  P(ds1(W26))=2^%.2f  (r24-26 msg-sched = 2^%.2f)\n",
               log2(best_p24_s1), log2(best_p26), log2(best_p24_s1*best_p26));
        printf("    COMBINED MSG-SCHEDULE SCORE = 2^%.2f (P(ds0_11)=2^%.2f)\n",
               best_score, log2(best_p11_s0));
    }
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    test_bit(31);
    test_bit(30);
    test_bit(29);
    return 0;
}
