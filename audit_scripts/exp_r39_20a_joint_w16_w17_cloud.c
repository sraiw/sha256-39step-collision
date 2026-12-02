/* exp_r39_20a_joint_w16_w17_cloud.c
 * Exhaustive 2^32 sweep of W0[16] on V2's fixed (A[10..15], E[12..15]) prefix
 * with NO T23 ROW_MASKS[16..17] assumptions — ONLY the exact message schedule
 * equations dW[18]=0 (ds1(W[16])=-dW[11]) and dW[31]=0 (ds0(W[16])=-dW[24]).
 * Checks dA[17] and dE[17] (which are independent of W0[17]!), then for every
 * promising W0[16] sweeps ALL 34,078,720 schedule-valid W0[17] words to find
 * ALL joint (W0[16], W0[17]) pairs yielding low-weight (dA[18], dE[18])!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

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

/* Minimum signed-digit (NAF) weight of a 32-bit modular difference mod 2^32 */
static inline int naf_w(u32 d) {
    /* Try both d and -d, plus standard NAF over 32-bit cyclic ring */
    int best = 32;
    for (int neg = 0; neg < 2; neg++) {
        uint64_t x = neg ? ((1ULL << 32) - (uint64_t)d) : (uint64_t)d;
        x &= 0xFFFFFFFFULL;
        int w = 0;
        while (x) {
            if (x & 1ULL) {
                w++;
                if (x & 2ULL) x += 1ULL;
                else x -= 1ULL;
            }
            x >>= 1;
        }
        if (w < best) best = w;
    }
    return best;
}

typedef struct { u32 A[2][43], E[2][43], W[2][39]; } St;
#define AA(s, m, i) (s)->A[m][(i) + 4]
#define EE(s, m, i) (s)->E[m][(i) + 4]

static St g_v2;
static u32 g_dW11, g_dW12, g_dW16, g_dW17, g_dW24;
static u32 g_T1_16_0, g_T1_16_1, g_T2_16_0, g_T2_16_1;
static u32 g_CE16_0, g_CE16_1, g_CA16_0, g_CA16_1;

#define NTHREADS 10
#define MAX_HITS 4000000

typedef struct {
    u32 w16;
    u32 dA16, dE16, dA17, dE17;
    int wA17, wE17, w16_tot;
} W16Hit;

static W16Hit *g_w16_hits;
static uint64_t g_n_w16_sched = 0;
static uint64_t g_n_w16_s0only = 0;
static uint64_t g_n_w16_s1only = 0;
static uint64_t g_n_w16_dA17_0 = 0;
static uint64_t g_n_w16_dA17_le1 = 0;
static uint64_t g_n_w16_dA17_le2 = 0;
static int g_n_w16_hits = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

typedef struct {
    int tid;
    uint64_t lo, hi;
} RangeArg;

static void *worker_w16(void *arg) {
    RangeArg *ra = (RangeArg *)arg;
    uint64_t loc_sched = 0, loc_s0 = 0, loc_s1 = 0;
    uint64_t loc_a0 = 0, loc_a1 = 0, loc_a2 = 0;
    W16Hit *buf = (W16Hit *)malloc(262144 * sizeof(W16Hit));
    int nb = 0;

    u32 a15_0 = AA(&g_v2, 0, 15), a14_0 = AA(&g_v2, 0, 14), a13_0 = AA(&g_v2, 0, 13);
    u32 a15_1 = AA(&g_v2, 1, 15), a14_1 = AA(&g_v2, 1, 14), a13_1 = AA(&g_v2, 1, 13);
    u32 e15_0 = EE(&g_v2, 0, 15), e14_0 = EE(&g_v2, 0, 14), e13_0 = EE(&g_v2, 0, 13);
    u32 e15_1 = EE(&g_v2, 1, 15), e14_1 = EE(&g_v2, 1, 14), e13_1 = EE(&g_v2, 1, 13);
    u32 d16 = g_dW16, neg_dW11 = -g_dW11, neg_dW24 = -g_dW24;
    u32 d17 = g_dW17;

    for (uint64_t w = ra->lo; w < ra->hi; w++) {
        u32 w0 = (u32)w;
        u32 w1 = w0 + d16;
        int ok0 = ((s0(w1) - s0(w0)) == neg_dW24);
        if (!ok0) continue;
        loc_s0++;
        int ok1 = ((s1(w1) - s1(w0)) == neg_dW11);
        if (!ok1) continue;
        loc_sched++;

        u32 e16_0 = g_CE16_0 + w0, e16_1 = g_CE16_1 + w0;
        u32 a16_0 = g_CA16_0 + w0, a16_1 = g_CA16_1 + w0;

        u32 t1_0 = e13_0 + S1(e16_0) + CH(e16_0, e15_0, e14_0) + K[17];
        u32 t1_1 = e13_1 + S1(e16_1) + CH(e16_1, e15_1, e14_1) + K[17] + d17;
        u32 t2_0 = S0(a16_0) + MAJ(a16_0, a15_0, a14_0);
        u32 t2_1 = S0(a16_1) + MAJ(a16_1, a15_1, a14_1);
        u32 dE17 = (a13_1 + t1_1) - (a13_0 + t1_0);
        u32 dA17 = (t1_1 + t2_1) - (t1_0 + t2_0);

        int wA = naf_w(dA17);
        int wE = naf_w(dE17);
        if (dA17 == 0) loc_a0++;
        if (wA <= 1) loc_a1++;
        if (wA <= 2) loc_a2++;

        /* Keep all with wA <= 2 OR w0 == V2 */
        if (wA <= 2 || w0 == g_v2.W[0][16]) {
            if (nb < 262144) {
                buf[nb++] = (W16Hit){ w0, a16_1 - a16_0, e16_1 - e16_0, dA17, dE17, wA, wE, wA + wE };
            }
        }
    }

    pthread_mutex_lock(&g_mtx);
    g_n_w16_s0only += loc_s0;
    g_n_w16_s1only += loc_s1;
    g_n_w16_sched += loc_sched;
    g_n_w16_dA17_0 += loc_a0;
    g_n_w16_dA17_le1 += loc_a1;
    g_n_w16_dA17_le2 += loc_a2;
    for (int i = 0; i < nb && g_n_w16_hits < MAX_HITS; i++) {
        g_w16_hits[g_n_w16_hits++] = buf[i];
    }
    pthread_mutex_unlock(&g_mtx);
    free(buf);
    return NULL;
}

/* Collect all schedule-valid W0[17] (34,078,720 words) into an array! */
static u32 *g_w17_all;
static uint32_t g_n_w17_all = 0;

static void *worker_collect_w17(void *arg) {
    RangeArg *ra = (RangeArg *)arg;
    size_t cap = 16000000;
    u32 *buf = (u32 *)malloc(cap * sizeof(u32));
    uint32_t nb = 0;
    u32 d17 = g_dW17, neg_dW12 = -g_dW12, neg_dW16 = -g_dW16;
    for (uint64_t w = ra->lo; w < ra->hi; w++) {
        u32 w0 = (u32)w, w1 = w0 + d17;
        if ((s0(w1) - s0(w0)) == neg_dW16 && (s1(w1) - s1(w0)) == neg_dW12) {
            if (nb < cap) buf[nb++] = w0;
        }
    }
    pthread_mutex_lock(&g_mtx);
    memcpy(g_w17_all + g_n_w17_all, buf, nb * sizeof(u32));
    g_n_w17_all += nb;
    pthread_mutex_unlock(&g_mtx);
    free(buf);
    return NULL;
}

static int cmp_w16(const void *a, const void *b) {
    const W16Hit *x = (const W16Hit *)a, *y = (const W16Hit *)b;
    if (x->wA17 != y->wA17) return x->wA17 - y->wA17;
    if (x->wE17 != y->wE17) return x->wE17 - y->wE17;
    return (x->w16 < y->w16) ? -1 : (x->w16 > y->w16);
}

typedef struct {
    u32 w16, w17;
    u32 dA17, dE17, dA18, dE18;
    int wA18, wE18;
} PairHit;

static PairHit g_pairs[4096];
static int g_n_pairs = 0;
static int g_cur_w16_idx_limit = 0;

typedef struct {
    int tid;
    int n_cand;
} PairWorkerArg;

static void *worker_pairs(void *arg) {
    PairWorkerArg *pa = (PairWorkerArg *)arg;
    u32 a15_0 = AA(&g_v2, 0, 15), a14_0 = AA(&g_v2, 0, 14), a13_0 = AA(&g_v2, 0, 13);
    u32 a15_1 = AA(&g_v2, 1, 15), a14_1 = AA(&g_v2, 1, 14), a13_1 = AA(&g_v2, 1, 13);
    u32 e15_0 = EE(&g_v2, 0, 15), e14_0 = EE(&g_v2, 0, 14), e13_0 = EE(&g_v2, 0, 13);
    u32 e15_1 = EE(&g_v2, 1, 15), e14_1 = EE(&g_v2, 1, 14), e13_1 = EE(&g_v2, 1, 13);
    u32 d17 = g_dW17;

    for (int ci = pa->tid; ci < pa->n_cand; ci += NTHREADS) {
        u32 w16 = g_w16_hits[ci].w16;
        u32 e16_0 = g_CE16_0 + w16, e16_1 = g_CE16_1 + w16;
        u32 a16_0 = g_CA16_0 + w16, a16_1 = g_CA16_1 + w16;

        u32 t1_17_0 = e13_0 + S1(e16_0) + CH(e16_0, e15_0, e14_0) + K[17];
        u32 t1_17_1 = e13_1 + S1(e16_1) + CH(e16_1, e15_1, e14_1) + K[17] + d17;
        u32 t2_17_0 = S0(a16_0) + MAJ(a16_0, a15_0, a14_0);
        u32 t2_17_1 = S0(a16_1) + MAJ(a16_1, a15_1, a14_1);
        u32 CE17_0 = a13_0 + t1_17_0, CE17_1 = a13_1 + t1_17_1;
        u32 CA17_0 = t1_17_0 + t2_17_0, CA17_1 = t1_17_1 + t2_17_1;

        /* Precompute round 18 invariants: dW[18] == 0! */
        u32 de14_const = e14_1 - e14_0;
        u32 da14_const = a14_1 - a14_0;

        for (uint32_t j = 0; j < g_n_w17_all; j++) {
            u32 w17 = g_w17_all[j];
            u32 e17_0 = CE17_0 + w17, e17_1 = CE17_1 + w17;
            u32 a17_0 = CA17_0 + w17, a17_1 = CA17_1 + w17;

            u32 dT1_18 = de14_const + (S1(e17_1) - S1(e17_0)) + (CH(e17_1, e16_1, e15_1) - CH(e17_0, e16_0, e15_0));
            u32 dE18 = da14_const + dT1_18;
            /* Fast filter: we want dE18 == 0 OR naf_w(dE18) <= 1 */
            if (dE18 != 0) {
                /* Quick check if power of 2 or -power of 2 */
                u32 p = dE18, m = -dE18;
                if ((p & (p - 1)) != 0 && (m & (m - 1)) != 0) continue;
            }
            u32 dT2_18 = (S0(a17_1) - S0(a17_0)) + (MAJ(a17_1, a16_1, a15_1) - MAJ(a17_0, a16_0, a15_0));
            u32 dA18 = dT1_18 + dT2_18;
            int wE18 = (dE18 == 0) ? 0 : 1;
            int wA18 = naf_w(dA18);
            if (wE18 + wA18 <= 1) {
                pthread_mutex_lock(&g_mtx);
                if (g_n_pairs < 4096) {
                    g_pairs[g_n_pairs++] = (PairHit){ w16, w17, g_w16_hits[ci].dA17, g_w16_hits[ci].dE17, dA18, dE18, wA18, wE18 };
                }
                pthread_mutex_unlock(&g_mtx);
            }
        }
    }
    return NULL;
}

static double now_s(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    double t0 = now_s();

    /* Build V2 exact state */
    const u32 CV_V2[8] = {0xaa79ff87,0x65c5bb49,0xd0a84bfd,0x90ccc398,0xfac64fb6,0x4ff7998a,0xb1af5ec5,0xaa1ed4d5};
    const u32 MX_V2[16] = {0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
                           0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0};
    memset(&g_v2, 0, sizeof(g_v2));
    for (int m = 0; m < 2; m++) {
        for (int j = 0; j < 4; j++) { AA(&g_v2, m, -1 - j) = CV_V2[j]; EE(&g_v2, m, -1 - j) = CV_V2[4 + j]; }
        for (int i = 0; i < 16; i++) g_v2.W[m][i] = MX_V2[i] + (m ? DL[i] : 0);
    }
    for (int r = 0; r < 39; r++) {
        if (r >= 16) for (int m = 0; m < 2; m++)
            g_v2.W[m][r] = s1(g_v2.W[m][r-2]) + g_v2.W[m][r-7] + s0(g_v2.W[m][r-15]) + g_v2.W[m][r-16];
        for (int m = 0; m < 2; m++) {
            u32 a=AA(&g_v2,m,r-1),b=AA(&g_v2,m,r-2),c=AA(&g_v2,m,r-3),d=AA(&g_v2,m,r-4);
            u32 e=EE(&g_v2,m,r-1),f=EE(&g_v2,m,r-2),g=EE(&g_v2,m,r-3),h=EE(&g_v2,m,r-4);
            u32 t1 = h + S1(e) + CH(e,f,g) + K[r] + g_v2.W[m][r];
            EE(&g_v2,m,r) = d + t1;
            AA(&g_v2,m,r) = t1 + S0(a) + MAJ(a,b,c);
        }
    }
    g_dW11 = g_v2.W[1][11] - g_v2.W[0][11];
    g_dW12 = g_v2.W[1][12] - g_v2.W[0][12];
    g_dW16 = g_v2.W[1][16] - g_v2.W[0][16];
    g_dW17 = g_v2.W[1][17] - g_v2.W[0][17];
    g_dW24 = g_v2.W[1][24] - g_v2.W[0][24];
    printf("V2 check: W0[16]=0x%08x W0[17]=0x%08x dW11=0x%08x dW12=0x%08x dW16=0x%08x dW17=0x%08x dW24=0x%08x\n",
           g_v2.W[0][16], g_v2.W[0][17], g_dW11, g_dW12, g_dW16, g_dW17, g_dW24);
    printf("V2 states: dA16=0x%08x dE16=0x%08x dA17=0x%08x dE17=0x%08x dA18=0x%08x dE18=0x%08x\n",
           AA(&g_v2,1,16)-AA(&g_v2,0,16), EE(&g_v2,1,16)-EE(&g_v2,0,16),
           AA(&g_v2,1,17)-AA(&g_v2,0,17), EE(&g_v2,1,17)-EE(&g_v2,0,17),
           AA(&g_v2,1,18)-AA(&g_v2,0,18), EE(&g_v2,1,18)-EE(&g_v2,0,18));

    g_T1_16_0 = EE(&g_v2,0,12) + S1(EE(&g_v2,0,15)) + CH(EE(&g_v2,0,15),EE(&g_v2,0,14),EE(&g_v2,0,13)) + K[16];
    g_T1_16_1 = EE(&g_v2,1,12) + S1(EE(&g_v2,1,15)) + CH(EE(&g_v2,1,15),EE(&g_v2,1,14),EE(&g_v2,1,13)) + K[16];
    g_T2_16_0 = S0(AA(&g_v2,0,15)) + MAJ(AA(&g_v2,0,15),AA(&g_v2,0,14),AA(&g_v2,0,13));
    g_T2_16_1 = S0(AA(&g_v2,1,15)) + MAJ(AA(&g_v2,1,15),AA(&g_v2,1,14),AA(&g_v2,1,13));
    g_CE16_0 = AA(&g_v2,0,12) + g_T1_16_0;
    g_CE16_1 = AA(&g_v2,1,12) + g_T1_16_1 + g_dW16;
    g_CA16_0 = g_T1_16_0 + g_T2_16_0;
    g_CA16_1 = g_T1_16_1 + g_T2_16_1 + g_dW16;

    /* Step 1: Exhaustive 2^32 scan of W0[16] */
    g_w16_hits = (W16Hit *)malloc(MAX_HITS * sizeof(W16Hit));
    pthread_t th[NTHREADS];
    RangeArg ra[NTHREADS];
    uint64_t chunk = (1ULL << 32) / NTHREADS;
    for (int t = 0; t < NTHREADS; t++) {
        ra[t].tid = t;
        ra[t].lo = t * chunk;
        ra[t].hi = (t == NTHREADS - 1) ? (1ULL << 32) : (t + 1) * chunk;
        pthread_create(&th[t], NULL, worker_w16, &ra[t]);
    }
    for (int t = 0; t < NTHREADS; t++) pthread_join(th[t], NULL);
    printf("\n[Phase 1: Exhaustive 2^32 W0[16] sweep in %.2fs]\n", now_s() - t0);
    printf("  ds0(W16)==-dW24 only : %llu\n", (unsigned long long)g_n_w16_s0only);
    printf("  BOTH dW18=0 & dW31=0 : %llu\n", (unsigned long long)g_n_w16_sched);
    printf("  dA[17] == 0          : %llu\n", (unsigned long long)g_n_w16_dA17_0);
    printf("  naf(dA[17]) <= 1     : %llu\n", (unsigned long long)g_n_w16_dA17_le1);
    printf("  naf(dA[17]) <= 2     : %llu\n", (unsigned long long)g_n_w16_dA17_le2);
    printf("  Saved W16 candidates : %d\n", g_n_w16_hits);

    qsort(g_w16_hits, g_n_w16_hits, sizeof(W16Hit), cmp_w16);
    printf("Top 25 W0[16] candidates (sorted by naf(dA17), naf(dE17)):\n");
    for (int i = 0; i < g_n_w16_hits && i < 25; i++) {
        W16Hit *h = &g_w16_hits[i];
        printf("  #%2d w16=0x%08x%s | dA16=0x%08x dE16=0x%08x | dA17=0x%08x(w%d) dE17=0x%08x(w%d)\n",
               i+1, h->w16, (h->w16 == g_v2.W[0][16]) ? " [V2]" : "     ",
               h->dA16, h->dE16, h->dA17, h->wA17, h->dE17, h->wE17);
    }

    /* Step 2: Collect all 34,078,720 schedule-valid W0[17] */
    double t1 = now_s();
    g_w17_all = (u32 *)malloc(40000000 * sizeof(u32));
    for (int t = 0; t < NTHREADS; t++) pthread_create(&th[t], NULL, worker_collect_w17, &ra[t]);
    for (int t = 0; t < NTHREADS; t++) pthread_join(th[t], NULL);
    printf("\n[Phase 2: Collected %u schedule-valid W0[17] in %.2fs]\n", g_n_w17_all, now_s() - t1);

    /* Step 3: Sweep ALL schedule-valid W0[17] across ALL 278 W0[16] with naf(dA17) <= 2! */
    int n_to_test = g_n_w16_hits;
    int test_cap = (n_to_test > 300) ? 300 : n_to_test;
    printf("[Phase 3: Sweeping ALL %u W0[17] across ALL %d/%d W0[16] with naf(dA17)<=2 ...]\n",
           g_n_w17_all, test_cap, n_to_test);
    double t2 = now_s();
    PairWorkerArg pa[NTHREADS];
    for (int t = 0; t < NTHREADS; t++) {
        pa[t].tid = t;
        pa[t].n_cand = test_cap;
        pthread_create(&th[t], NULL, worker_pairs, &pa[t]);
    }
    for (int t = 0; t < NTHREADS; t++) pthread_join(th[t], NULL);
    printf("Phase 3 done in %.2fs: found %d joint (W16, W17) pairs with naf(dA18)+naf(dE18) <= 1!\n",
           now_s() - t2, g_n_pairs);
    for (int i = 0; i < g_n_pairs && i < 60; i++) {
        PairHit *p = &g_pairs[i];
        printf("  PAIR #%2d w16=0x%08x w17=0x%08x%s | dA17=0x%08x dE17=0x%08x | dA18=0x%08x(w%d) dE18=0x%08x(w%d)\n",
               i+1, p->w16, p->w17,
               (p->w16 == g_v2.W[0][16] && p->w17 == g_v2.W[0][17]) ? " [V2 EXACT]" : "",
               p->dA17, p->dE17, p->dA18, p->wA18, p->dE18, p->wE18);
    }
    free(g_w16_hits);
    free(g_w17_all);
    return 0;
}
