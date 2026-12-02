/* exp_r39_20i_b31_w0_smc.c
 * Exact 8-seed r=18..38 SMC on the CONCRETE CaDiCaL SAT right-half hit [w0] from b31_20h_hits.txt!
 *   A0[14..17] (idx 18..21) = [0x94d88a30, 0x064f9e00, 0xbd62da74, 0xa2cabf04]
 *   A1[14..17] (idx 18..21) = [0x14d08a70, 0x26439c40, 0xb760da74, 0xa2cabf04]
 *   E0[14..17] (idx 18..21) = [0x6f8f41ac, 0x2b715e06, 0xa8d109f7, 0xf6ad7e1c]
 *   E1[14..17] (idx 18..21) = [0x6f8f41ac, 0x0b715e06, 0xa8d10bf7, 0xf7a8461f]
 *   W0[12]=0xa1224c2a, W0[16]=0x7701c203, W0[17]=0x5d4b2de3, dW11=0x0c03b558, ds0_11=0xbffe7cc1
 * Verifies exact r=18..38 collision hits AND measures exact mean + 99% Student-t LCB of p_tail([w0])!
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

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    const u32 D8 = 0x80000000u, T8 = 0x10ffe000u;
    const u32 D9 = 0xef002000u, T9 = 0x06020000u;
    const u32 D10 = 0x80000000u, T10 = 0x10ffe000u;
    const u32 D11 = 0x0c03b558u, DS0_11 = 0xbffe7cc1u;
    const u32 D12 = 0xffdfd000u;

    /* Find one valid W11 with s0(W11+D11)-s0(W11) == DS0_11 */
    seed_rng(12345);
    u32 w11 = 0;
    for (uint64_t it = 0; it < 50000000ULL; it++) {
        u32 w = r32();
        if ((s0(w + D11) - s0(w)) == DS0_11) { w11 = w; break; }
    }
    if (!w11) { printf("Failed to find W11!\n"); return 1; }
    printf("Found W11=0x%08x (ds0(W11)=0x%08x)\n", w11, s0(w11 + D11) - s0(w11));

    St base; memset(&base, 0, sizeof(base));
    AA(&base,0,14)=0x94d88a30u; AA(&base,1,14)=0x14d08a70u;
    AA(&base,0,15)=0x064f9e00u; AA(&base,1,15)=0x26439c40u;
    AA(&base,0,16)=0xbd62da74u; AA(&base,1,16)=0xb760da74u;
    AA(&base,0,17)=0xa2cabf04u; AA(&base,1,17)=0xa2cabf04u;
    EE(&base,0,14)=0x6f8f41acu; EE(&base,1,14)=0x6f8f41acu;
    EE(&base,0,15)=0x2b715e06u; EE(&base,1,15)=0x0b715e06u;
    EE(&base,0,16)=0xa8d109f7u; EE(&base,1,16)=0xa8d10bf7u;
    EE(&base,0,17)=0xf6ad7e1cu; EE(&base,1,17)=0xf7a8461fu;
    base.W[0][11] = w11;         base.W[1][11] = w11 + D11;
    base.W[0][12] = 0xa1224c2au; base.W[1][12] = 0xa1021c2au;
    base.W[0][16] = 0x7701c203u; base.W[1][16] = 0x6601e203u;
    base.W[0][17] = 0x5d4b2de3u; base.W[1][17] = 0xdd4b2de3u;
    for (int r = 0; r < 16; r++) if (r < 8 || r > 12) { u32 w = r32(); base.W[0][r] = base.W[1][r] = w; }

    /* Verify exact schedule equations of [w0] */
    if ((s0(base.W[1][16]) - s0(base.W[0][16])) != (u32)(-T9)) { printf("BAD s0_16\n"); return 1; }
    if ((s1(base.W[1][16]) - s1(base.W[0][16])) != (u32)(-D11)) { printf("BAD s1_16\n"); return 1; }
    if ((s0(base.W[1][12]) - s0(base.W[0][12])) != (u32)(-D11)) { printf("BAD s0_12\n"); return 1; }
    if ((s0(base.W[1][17]) - s0(base.W[0][17])) != T8) { printf("BAD s0_17\n"); return 1; }
    if ((s1(base.W[1][17]) - s1(base.W[0][17])) != (u32)(-D12)) { printf("BAD s1_17\n"); return 1; }
    printf("All 5 schedule equations of [w0] VERIFIED EXACT!\n");

    static u32 w8_pool[65536], w9_pool[65536], w10_pool[65536];
    int n8 = 0, n9 = 0, n10 = 0;
    while (n8 < 65536) { u32 w = r32(); if ((s0(w + D8) - s0(w)) == T8) w8_pool[n8++] = w; }
    while (n9 < 65536) { u32 w = r32(); if ((s0(w + D9) - s0(w)) == T9) w9_pool[n9++] = w; }
    while (n10 < 65536) { u32 w = r32(); if ((s0(w + D10) - s0(w)) == T10) w10_pool[n10++] = w; }

    const u32 MA_D[6] = {0x80000000u, 0, 0, 0, 0, 0};
    const u32 ME_M[6] = {0x00000000u, 0x00100040u, 0x06020000u, 0, 0x00000000u, 0x80000000u};
    const u32 ME_V[6] = {0x00000000u, 0x00100000u, 0x06020000u, 0, 0x00000000u, 0x00000000u};
    const u32 ME_D[6] = {0x00000000u, 0x00100040u, 0x06020000u, 0, 0x80000000u, 0x00000000u};

    const int N = 512;
    St *cur = (St *)malloc(N * sizeof(St)), *nx = (St *)malloc(N * sizeof(St));
    const uint64_t seeds[8] = {1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008};
    double lin_vals[8]; int n_ok = 0;

    printf("\n=== 8-SEED EXACT SMC ON CONCRETE CaDiCaL b=31 HIT [w0] (hw17=8, hw16=1, hw15=1) ===\n");
    for (int si = 0; si < 8; si++) {
        seed_rng(seeds[si]);
        for (int i = 0; i < N; i++) cur[i] = base;
        double lv[6] = {0}; int stalled = 0;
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
                if (tries > 500000000ULL) { stalled = r; break; }
                int idx = (int)(nxt() % N);
                u32 ex = (r32() & ~ME_M[ri]) | ME_V[ri];
                u32 wx = ex - p_CE0[idx];
                u32 ey = p_CE1[idx] + wx;
                if ((ex ^ ey) != ME_D[ri]) continue;
                u32 ax = p_CA0[idx] + wx, ay = p_CA1[idx] + wx;
                if ((ax ^ ay) != MA_D[ri]) continue;
                if (r < 23) {
                    int nr = r + 1; St *s = &cur[idx];
                    u32 t1_0 = EE(s,0,nr-4) + S1(ex) + CH(ex, EE(s,0,nr-2), EE(s,0,nr-3));
                    u32 t1_1 = EE(s,1,nr-4) + S1(ey) + CH(ey, EE(s,1,nr-2), EE(s,1,nr-3));
                    u32 t2_0 = S0(ax) + MAJ(ax, AA(s,0,nr-2), AA(s,0,nr-3));
                    u32 t2_1 = S0(ay) + MAJ(ay, AA(s,1,nr-2), AA(s,1,nr-3));
                    u32 de_nx = (AA(s,1,nr-4) + t1_1) - (AA(s,0,nr-4) + t1_0);
                    u32 da_nx = (t1_1 + t2_1) - (t1_0 + t2_0);
                    if (da_nx != 0) continue;
                    if (nr == 19 && de_nx != 0xfff00040u) continue;
                    if (nr == 20 && de_nx != 0xf9fe0000u) continue;
                    if (nr == 21 && de_nx != 0u) continue;
                    if (nr == 22 && de_nx != 0x80000000u) continue;
                    if (nr == 23 && de_nx != 0u) continue;
                }
                St s = cur[idx];
                s.W[0][r] = wx; s.W[1][r] = wx;
                EE(&s,0,r) = ex; EE(&s,1,r) = ey; AA(&s,0,r) = ax; AA(&s,1,r) = ay;
                nx[got++] = s;
            }
            free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1);
            if (stalled) break;
            lv[ri] = log2((double)(N - 1) / (double)(tries - 1)) - (double)__builtin_popcount(ME_M[ri]);
            St *tmp = cur; cur = nx; nx = tmp;
        }
        if (stalled) { printf("  seed=%llu STALLED at r=%d\n", (unsigned long long)seeds[si], stalled); continue; }
        int T_rep = 2048; uint64_t prop = (uint64_t)N * T_rep, succ = 0;
        for (uint64_t k = 0; k < prop; k++) {
            St s = cur[k % N];
            u32 w8 = w8_pool[nxt() & 65535], w9 = w9_pool[nxt() & 65535], w10 = w10_pool[nxt() & 65535];
            s.W[0][8]=w8; s.W[1][8]=w8+D8; s.W[0][9]=w9; s.W[1][9]=w9+D9; s.W[0][10]=w10; s.W[1][10]=w10+D10;
            for (int r = 24; r < 39; r++) { sched_r(&s, r); step_r(&s, r); }
            int eq = 1;
            for (int i = 35; i < 39; i++) if (AA(&s,0,i)!=AA(&s,1,i)||EE(&s,0,i)!=EE(&s,1,i)) { eq=0; break; }
            succ += eq;
        }
        double lp = lv[0]+lv[1]+lv[2]+lv[3]+lv[4]+lv[5];
        double ql = (succ > 0) ? (exp2(lp) * ((double)succ / (double)prop)) : 0.0;
        lin_vals[n_ok++] = ql;
        printf("  seed=%llu | lv=[%.2f,%.2f,%.2f,%.2f,%.2f,%.2f] sum=%.2f | hits=%llu/%llu (%.2f) | log2(p_tail)=%.3f\n",
               (unsigned long long)seeds[si], lv[0],lv[1],lv[2],lv[3],lv[4],lv[5], lp,
               (unsigned long long)succ, (unsigned long long)prop,
               succ ? log2((double)succ/prop) : -999.0, ql > 0 ? log2(ql) : -999.0);
    }
    double mean = 0; for (int i = 0; i < n_ok; i++) mean += lin_vals[i]; mean /= n_ok;
    double var = 0; for (int i = 0; i < n_ok; i++) var += (lin_vals[i] - mean)*(lin_vals[i] - mean);
    double sd = sqrt(var / (n_ok - 1));
    double lcb99 = mean - 2.99795 * sd / sqrt((double)n_ok);
    printf("==> [b=31 CONCRETE [w0] (hw17=8)] mean p_tail = 2^%.3f | 99%% t-LCB = 2^%.3f (vs V2 b=30: 2^-74.350!)\n",
           log2(mean), lcb99 > 0 ? log2(lcb99) : -999.0);
    printf("==> PLUS F8*F9*F10 gain = +1.66 bits (2^-11.98 vs 2^-13.64) => NET GAIN vs V2 = %+.2f bits!\n",
           (log2(mean) - (-74.350)) + 1.66);
    free(cur); free(nx);
    return 0;
}
