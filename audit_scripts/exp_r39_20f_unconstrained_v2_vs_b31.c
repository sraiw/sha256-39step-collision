/* exp_r39_20f_unconstrained_v2_vs_b31.c
 * 1. Exact apples-to-apples SMC audit on V2 (b=30) WITH and WITHOUT check_lin18/ME_M[0]
 *    (so we know whether 20e's +6.71 bit jump is genuine b=31 + hw(xE17)=6 gain OR also
 *    recovers free bits on V2 itself!).
 * 2. Finds exact highest-probability (dW11, ds1_24) for exact 2*V2 b=31 schedule:
 *      dW8=dW10=dW17=dW26=0x80000000, T8=0x10ffe000, dW9=dW16=0xef002000,
 *      dW24=0x06020000, dW12=0xffdfd000!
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

static void run_v2_unconstrained_smc(St start_st, int N) {
    const u32 D8 = 0x40000000u, T8 = 0x087ff000u, D9 = 0xf7801000u, T9 = 0x03010000u;
    static u32 w8_pool[65536], w9_pool[65536];
    int n8 = 0, n9 = 0;
    seed_rng(777);
    while (n8 < 65536) { u32 w = r32(); if ((s0(w + D8) - s0(w)) == T8) w8_pool[n8++] = w; }
    while (n9 < 65536) { u32 w = r32(); if ((s0(w + D9) - s0(w)) == T9) w9_pool[n9++] = w; }

    /* Relaxed V2 masks: NO check_lin18, NO ME_M[0] pin (only exact r+1 mod compat + dE18=0, dA18=-2^30)!
     * Wait: at r=18, A18_30 must be 1 for dA18=-2^30 (xor 0x40000000); we enforce (ax^ay)==0x40000000 && (ay-ax)==0xc0000000.
     * At r=22, E22_30=1 for dE22=-2^30 (xor 0x40000000).
     * At r=23, E23_30=0 for CH at r=24. */
    const u32 MA_D[6] = {0x40000000u, 0, 0, 0, 0, 0};
    const u32 ME_M[6] = {0x00000000u, 0x00080020u, 0x03010000u, 0, 0x40000000u, 0x40000000u};
    const u32 ME_V[6] = {0x00000000u, 0x00080000u, 0x03010000u, 0, 0x40000000u, 0x00000000u};
    const u32 ME_D[6] = {0x00000000u, 0x00080020u, 0x03010000u, 0, 0x40000000u, 0x00000000u};

    St *cur = (St *)malloc(N * sizeof(St));
    St *nx  = (St *)malloc(N * sizeof(St));
    const uint64_t seeds[4] = {1001, 1002, 1003, 1004};
    printf("=== V2 (b=30) UNCONSTRAINED r=18..38 SMC (NO check_lin18, NO ME_M[0]!) ===\n");
    double sum_q = 0;
    for (int si = 0; si < 4; si++) {
        seed_rng(seeds[si]);
        for (int i = 0; i < N; i++) cur[i] = start_st;
        double lv[6] = {0};
        for (int r = 18; r <= 23; r++) {
            int ri = r - 18;
            u32 *p_CE0 = (u32 *)malloc(N * sizeof(u32)), *p_CE1 = (u32 *)malloc(N * sizeof(u32));
            u32 *p_CA0 = (u32 *)malloc(N * sizeof(u32)), *p_CA1 = (u32 *)malloc(N * sizeof(u32));
            for (int i = 0; i < N; i++) {
                St *s = &cur[i];
                u32 T1_0 = EE(s,0,r-4) + S1(EE(s,0,r-1)) + CH(EE(s,0,r-1),EE(s,0,r-2),EE(s,0,r-3)) + K[r];
                u32 T1_1 = EE(s,1,r-4) + S1(EE(s,1,r-1)) + CH(EE(s,1,r-1),EE(s,1,r-2),EE(s,1,r-3)) + K[r];
                u32 T2_0 = S0(AA(s,0,r-1)) + MAJ(AA(s,0,r-1),AA(s,0,r-2),AA(s,0,r-3));
                u32 T2_1 = S0(AA(s,1,r-1)) + MAJ(AA(s,1,r-1),AA(s,1,r-2),AA(s,1,r-3));
                p_CE0[i] = AA(s,0,r-4) + T1_0; p_CE1[i] = AA(s,1,r-4) + T1_1;
                p_CA0[i] = T1_0 + T2_0;        p_CA1[i] = T1_1 + T2_1;
            }
            int got = 0; uint64_t tries = 0;
            while (got < N) {
                tries++;
                int idx = (int)(nxt() % N);
                u32 ex = (r32() & ~ME_M[ri]) | ME_V[ri];
                u32 wx = ex - p_CE0[idx];
                u32 ey = p_CE1[idx] + wx;
                if ((ex ^ ey) != ME_D[ri]) continue;
                u32 ax = p_CA0[idx] + wx, ay = p_CA1[idx] + wx;
                if ((ax ^ ay) != MA_D[ri]) continue;
                if (r == 18 && (ay - ax) != 0xc0000000u) continue;
                if (r < 23) {
                    int nr = r + 1; St *s = &cur[idx];
                    u32 t1_0 = EE(s,0,nr-4) + S1(ex) + CH(ex, EE(s,0,nr-2), EE(s,0,nr-3));
                    u32 t1_1 = EE(s,1,nr-4) + S1(ey) + CH(ey, EE(s,1,nr-2), EE(s,1,nr-3));
                    u32 t2_0 = S0(ax) + MAJ(ax, AA(s,0,nr-2), AA(s,0,nr-3));
                    u32 t2_1 = S0(ay) + MAJ(ay, AA(s,1,nr-2), AA(s,1,nr-3));
                    u32 de_nx = (AA(s,1,nr-4) + t1_1) - (AA(s,0,nr-4) + t1_0);
                    u32 da_nx = (t1_1 + t2_1) - (t1_0 + t2_0);
                    if (da_nx != 0) continue;
                    if (nr == 19 && de_nx != 0xfff80020u) continue;
                    if (nr == 20 && de_nx != 0xfcff0000u) continue;
                    if (nr == 21 && de_nx != 0u) continue;
                    if (nr == 22 && de_nx != 0xc0000000u) continue;
                    if (nr == 23 && de_nx != 0u) continue;
                }
                St s = cur[idx];
                s.W[0][r] = wx; s.W[1][r] = wx;
                EE(&s,0,r) = ex; EE(&s,1,r) = ey; AA(&s,0,r) = ax; AA(&s,1,r) = ay;
                nx[got++] = s;
            }
            free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1);
            lv[ri] = log2((double)(N - 1) / (double)(tries - 1)) - (double)__builtin_popcount(ME_M[ri]);
            St *tmp = cur; cur = nx; nx = tmp;
        }
        int T_rep = 2048; uint64_t prop = (uint64_t)N * T_rep, succ = 0;
        for (uint64_t k = 0; k < prop; k++) {
            St s = cur[k % N];
            u32 w8 = w8_pool[nxt() & 65535], w9 = w9_pool[nxt() & 65535];
            s.W[0][8] = w8; s.W[1][8] = w8 + D8; s.W[0][9] = w9; s.W[1][9] = w9 + D9;
            for (int r = 24; r < 39; r++) { sched_r(&s, r); step_r(&s, r); }
            int eq = 1;
            for (int i = 35; i < 39; i++) if (AA(&s,0,i)!=AA(&s,1,i)||EE(&s,0,i)!=EE(&s,1,i)) { eq=0; break; }
            succ += eq;
        }
        double lp = lv[0]+lv[1]+lv[2]+lv[3]+lv[4]+lv[5];
        double ql = exp2(lp) * ((double)succ / (double)prop);
        sum_q += ql;
        printf("  seed=%llu | lv=[%.2f,%.2f,%.2f,%.2f,%.2f,%.2f] sum=%.2f | hits=%llu/%llu (%.2f) | log2(p_tail)=%.3f\n",
               (unsigned long long)seeds[si], lv[0],lv[1],lv[2],lv[3],lv[4],lv[5], lp,
               (unsigned long long)succ, (unsigned long long)prop, log2((double)succ/prop), log2(ql));
    }
    printf("==> [V2 UNCONSTRAINED] mean p_tail = 2^%.3f (vs c101 constrained 2^-74.350!)\n\n", log2(sum_q / 4.0));
    free(cur); free(nx);
}

static void find_2xV2_b31(void) {
    printf("=== EXACT 2*V2 b=31 SCHEDULE (dW8=dW10=dW17=dW26=0x80000000, dW9=dW16=0xef002000, dW24=0x06020000, dW12=0xffdfd000) ===\n");
    u32 dW9 = 0xef002000u, dW24 = 0x06020000u, dW12 = 0xffdfd000u;
    int c9 = 0;
    for (int i = 0; i < 1000000; i++) { u32 w = r32(); if ((s0(w + dW9) - s0(w)) == dW24) c9++; }
    printf("  P(F9) = %.6f (2^%.3f)\n", c9 / 1e6, log2(c9 / 1e6));

    /* Hash ds1(W24) */
    #define BHT (1<<20)
    static u32 hk[BHT]; static uint32_t hc[BHT]; static uint8_t hu[BHT];
    memset(hu, 0, sizeof(hu));
    const int N24 = 2000000;
    for (int it = 0; it < N24; it++) {
        u32 w = r32(); u32 k = s1(w + dW24) - s1(w);
        u32 h = (k * 2654435761u) >> 12;
        for (int p = 0; p < 64; p++) {
            u32 i = (h + p) & (BHT - 1);
            if (!hu[i]) { hu[i] = 1; hk[i] = k; hc[i] = 1; break; }
            if (hk[i] == k) { hc[i]++; break; }
        }
    }
    /* Sample W16 with ds0(W16)==-dW24 -> collect distinct dW11 */
    u32 seen11[64]; int n11 = 0;
    for (int it = 0; it < 2000000 && n11 < 32; it++) {
        u32 w = r32();
        if ((s0(w + dW9) - s0(w)) != (u32)(-dW24)) continue;
        u32 d11 = -(s1(w + dW9) - s1(w));
        int dup = 0; for (int j = 0; j < n11; j++) if (seen11[j] == d11) { dup = 1; break; }
        if (!dup) seen11[n11++] = d11;
    }
    printf("  Checking %d distinct dW11 values from W16...\n", n11);
    for (int j = 0; j < n11; j++) {
        u32 d11 = seen11[j];
        int ok12 = 0;
        for (int it = 0; it < 50000; it++) { u32 w = r32(); if ((s0(w + dW12) - s0(w)) == (u32)(-d11)) { ok12++; break; } }
        if (!ok12) continue;
        uint32_t bc = 0; u32 bds1 = 0;
        for (int it = 0; it < 30000; it++) {
            u32 w = r32(); u32 need = -(s0(w + d11) - s0(w));
            u32 h = (need * 2654435761u) >> 12;
            for (int p = 0; p < 64; p++) {
                u32 i = (h + p) & (BHT - 1);
                if (!hu[i]) break;
                if (hk[i] == need) { if (hc[i] > bc) { bc = hc[i]; bds1 = need; } break; }
            }
        }
        if (bc > 2000) {
            printf("    dW11=0x%08x (2*V2=0x0c03b9a8, xor=%08x) | ds1_24=0x%08x (P=2^%.2f) | ds0_11=0x%08x\n",
                   d11, d11 ^ 0x0c03b9a8u, bds1, log2((double)bc / N24), -bds1);
        }
    }
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    const u32 CV_V2[8] = {0xaa79ff87,0x65c5bb49,0xd0a84bfd,0x90ccc398,0xfac64fb6,0x4ff7998a,0xb1af5ec5,0xaa1ed4d5};
    const u32 MX_V2[16] = {0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
                           0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0};
    St v2; memset(&v2, 0, sizeof(v2));
    for (int m = 0; m < 2; m++) {
        for (int j = 0; j < 4; j++) { AA(&v2,m,-1-j)=CV_V2[j]; EE(&v2,m,-1-j)=CV_V2[4+j]; }
        for (int i = 0; i < 16; i++) v2.W[m][i] = MX_V2[i] + (m ? DL[i] : 0);
    }
    for (int r = 0; r < 18; r++) { if (r >= 16) sched_r(&v2, r); step_r(&v2, r); }

    run_v2_unconstrained_smc(v2, 512);
    seed_rng(42);
    find_2xV2_b31();
    return 0;
}
