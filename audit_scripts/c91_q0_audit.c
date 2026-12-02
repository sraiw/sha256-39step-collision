#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>

static inline uint32_t ror32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
static inline uint32_t s0(uint32_t x) { return ror32(x, 7) ^ ror32(x, 18) ^ (x >> 3); }
static inline uint32_t Q0(uint32_t u) { return s0(u) - u; }

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

#define SLICE_BITS 4
#define N_SLICES (1u << SLICE_BITS)
#define SLICE_SIZE (1u << (32 - SLICE_BITS)) /* 2^28 = 256M bytes per slice */
#define SLICE_MASK (SLICE_SIZE - 1u)
#define MAX_K 32

typedef struct {
    uint32_t slice_id;
    uint8_t *buf;
    uint64_t hist[MAX_K];
    uint32_t max_k;
} WorkerArg;

static void *slice_worker(void *vp) {
    WorkerArg *a = (WorkerArg *)vp;
    uint8_t *buf = a->buf;
    memset(buf, 0, SLICE_SIZE);
    uint32_t target = a->slice_id;
    for (uint32_t u = 0; ; u++) {
        uint32_t y = Q0(u);
        if ((y >> (32 - SLICE_BITS)) == target) {
            uint32_t idx = y & SLICE_MASK;
            if (buf[idx] < 255) buf[idx]++;
        }
        if (u == 0xFFFFFFFFu) break;
    }
    memset(a->hist, 0, sizeof(a->hist));
    uint32_t mk = 0;
    for (uint32_t i = 0; i < SLICE_SIZE; i++) {
        uint32_t k = buf[i];
        if (k > mk) mk = k;
        if (k >= MAX_K - 1) a->hist[MAX_K - 1]++;
        else a->hist[k]++;
    }
    a->max_k = mk;
    return NULL;
}

int main(void) {
    double t0 = now_sec();
    int nt = 8;
    pthread_t th[8];
    WorkerArg args[8];
    for (int i = 0; i < nt; i++) {
        args[i].buf = (uint8_t *)malloc(SLICE_SIZE);
        if (!args[i].buf) { fprintf(stderr, "malloc failed\n"); return 1; }
    }

    uint64_t total_hist[MAX_K] = {0};
    uint32_t global_max_k = 0;

    for (uint32_t pass = 0; pass < N_SLICES; pass += nt) {
        for (int i = 0; i < nt; i++) {
            args[i].slice_id = pass + i;
            pthread_create(&th[i], NULL, slice_worker, &args[i]);
        }
        for (int i = 0; i < nt; i++) {
            pthread_join(th[i], NULL);
            for (int k = 0; k < MAX_K; k++) total_hist[k] += args[i].hist[k];
            if (args[i].max_k > global_max_k) global_max_k = args[i].max_k;
        }
    }
    for (int i = 0; i < nt; i++) free(args[i].buf);
    double dt = now_sec() - t0;

    uint64_t sum_g = 0, sum_u = 0;
    double sum_k2 = 0.0;
    for (int k = 0; k < MAX_K; k++) {
        sum_g += total_hist[k];
        sum_u += (uint64_t)k * total_hist[k];
        sum_k2 += (double)k * (double)k * (double)total_hist[k];
    }

    printf("=== EXACT Q_0(u) = s0(u) - u MULTIPLICITY AUDIT (all 2^32 inputs, %.2fs) ===\n", dt);
    printf("Check: sum(h[k]) = %llu (expect 4294967296), sum(k*h[k]) = %llu (expect 4294967296), max_k = %u\n",
           (unsigned long long)sum_g, (unsigned long long)sum_u, global_max_k);
    double N = 4294967296.0;
    uint64_t ge5 = 0;
    for (int k = 0; k <= (int)global_max_k && k < MAX_K; k++) {
        printf("  k=%2d: %12llu  (p_k = %.9f)\n", k, (unsigned long long)total_hist[k], (double)total_hist[k] / N);
        if (k >= 5) ge5 += total_hist[k];
    }
    printf("  k>=5: %12llu  (p_>=5 = %.9f)\n", (unsigned long long)ge5, (double)ge5 / N);
    printf("  E[K] = %.9f, E[K^2] = %.9f, Var(K) = %.9f (Poisson(1): E[K^2]=2.000)\n",
           (double)sum_u / N, sum_k2 / N, sum_k2 / N - 1.0);

    printf("\n=== EXPECTED (W16, W17) PAIRS PER a0 BY TABLE ARCHITECTURE ===\n");
    for (int cap = 1; cap <= 4; cap++) {
        double e_single = 0.0;
        for (int k = 1; k <= (int)global_max_k && k < MAX_K; k++) {
            int m = k < cap ? k : cap;
            e_single += (double)m * (double)total_hist[k] / N;
        }
        double e_pairs = e_single * e_single;
        printf("  %d-slot flat (%2d GiB): E[min(K,%d)] = %.9f | E[pairs/a0] = %.9f (2^%.4f, loss = %.4f bits)\n",
               cap, 16 * cap, cap, e_single, e_pairs, log2(e_pairs), -log2(e_pairs));
    }
    printf("  Full CSR   (~19-20 GiB): E[K] = 1.000000000 | E[pairs/a0] = 1.000000000 (2^0.0000, loss = 0.0000 bits)\n");
    printf("  Bit recovery of Full CSR vs 1-slot flat: +%.4f bits\n",
           -2.0 * log2((double)(sum_g - total_hist[0]) / N));
    printf("  Bit recovery of Full CSR vs 2-slot flat: +%.4f bits\n",
           -2.0 * log2(((double)total_hist[1] + 2.0 * (double)(sum_g - total_hist[0] - total_hist[1])) / N));
    return 0;
}
