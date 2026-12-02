/*
 * exp_r39_8c_smc_verify_cli.c — Parameterized 8-Seed Matched SMC Tail Verifier (c101 exact protocol)
 * Parallelized across 8 independent seed threads (bit-identical per-seed RNG & arithmetic to c101!).
 *
 * Usage:
 *   ./r39_smc_cli <E17> <E16> <E15> <E14> <E13> <E12> <E11> <v*> <expected_T>
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <pthread.h>

typedef uint32_t u32;
typedef uint64_t u64;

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

typedef struct { u64 rs[4]; } Rng;
static inline u64 rotl64(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
static inline u64 nxt(Rng *r) {
    u64 res = rotl64(r->rs[1] * 5, 7) * 9, t = r->rs[1] << 17;
    r->rs[2] ^= r->rs[0]; r->rs[3] ^= r->rs[1]; r->rs[1] ^= r->rs[2]; r->rs[0] ^= r->rs[3];
    r->rs[2] ^= t; r->rs[3] = rotl64(r->rs[3], 45);
    return res;
}
static void seed_rng(Rng *r, u64 s) {
    for (int i = 0; i < 4; i++) {
        s += 0x9e3779b97f4a7c15ULL;
        u64 z = s;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->rs[i] = z ^ (z >> 31);
    }
}
static inline u32 r32(Rng *r) { return (u32)(nxt(r) >> 32); }

typedef struct { u32 A[2][43], E[2][43], W[2][39]; } St;
#define AA(s, m, i) (s)->A[m][(i) + 4]
#define EE(s, m, i) (s)->E[m][(i) + 4]

static const u32 D8 = 0x40000000u, T8 = 0x087ff000u;
static const u32 D9 = 0xf7801000u, T9 = 0x03010000u;
static const u32 D10 = 0xc0000000u, T10 = 0x087ff000u;
static const u32 MASK8 = 0xCC19E60Cu, MASK9 = 0xF9983C0Fu;

static inline int inF8(u32 w) { return (s0(w + D8) - s0(w)) == T8; }
static inline int inF9(u32 w) { return (s0(w + D9) - s0(w)) == T9; }
static inline int inF10(u32 w) { return (s0(w + D10) - s0(w)) == T10; }

static u32 pat8[2048], pat9[4096];
static int n_pat8 = 0, n_pat9 = 0;
static u32 *g_elig_w10 = NULL;
static u64 g_n_elig_w10 = 0, g_cap_w10 = 0;

static u32 g_a8, g_a7, g_e12, g_e11, g_c6, g_vt, g_g10;
static uint8_t g_reach[33][4];
static St g_st_start;

static void dfs_collect(int b, u32 a2, int cc, int bs) {
    if (b == 32) {
        u32 w10 = g_g10 - a2;
        if (inF10(w10)) {
            if (g_n_elig_w10 == g_cap_w10) {
                g_cap_w10 = g_cap_w10 ? g_cap_w10 * 2 : (1ULL << 20);
                g_elig_w10 = (u32 *)realloc(g_elig_w10, g_cap_w10 * sizeof(u32));
            }
            g_elig_w10[g_n_elig_w10++] = w10;
        }
        return;
    }
    int a8b=(g_a8>>b)&1, a7b=(g_a7>>b)&1, e12b=(g_e12>>b)&1, e11b=(g_e11>>b)&1;
    int c6b=(g_c6>>b)&1, vb=(g_vt>>b)&1;
    for (int a2b = 0; a2b < 2; a2b++) {
        int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
        if (b == 30 && e10b != e11b) continue;
        int mb = (a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb = e12b ? e11b : e10b;
        int diff = mb - chb - bs;
        if ((diff & 1) != vb) continue;
        int nbs = diff < 0 ? 1 : 0;
        if (g_reach[b+1][ncc*2 + nbs]) dfs_collect(b + 1, a2 | ((u32)a2b << b), ncc, nbs);
    }
}

static void init_tables(void) {
    u32 sub = 0;
    do { if (inF8(sub)) pat8[n_pat8++] = sub; sub = (sub - MASK8) & MASK8; } while (sub != 0);
    sub = 0;
    do { if (inF9(sub)) pat9[n_pat9++] = sub; sub = (sub - MASK9) & MASK9; } while (sub != 0);
    memset(g_reach, 0, sizeof(g_reach));
    for (int st = 0; st < 4; st++) g_reach[32][st] = 1;
    for (int b = 31; b >= 0; b--) {
        int a8b=(g_a8>>b)&1, a7b=(g_a7>>b)&1, e12b=(g_e12>>b)&1, e11b=(g_e11>>b)&1;
        int c6b=(g_c6>>b)&1, vb=(g_vt>>b)&1;
        for (int cc = 0; cc < 2; cc++) for (int bs = 0; bs < 2; bs++) {
            for (int a2b = 0; a2b < 2; a2b++) {
                int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                if (b == 30 && e10b != e11b) continue;
                int mb = (a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb = e12b ? e11b : e10b;
                int diff = mb - chb - bs;
                if ((diff & 1) != vb) continue;
                int nbs = diff < 0 ? 1 : 0;
                if (g_reach[b+1][ncc*2 + nbs]) g_reach[b][cc*2 + bs] = 1;
            }
        }
    }
    dfs_collect(0, 0u, 0, 0);
}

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
static St build_start(const u32 cv[8], const u32 mx[16], const u32 my[16]) {
    St s; memset(&s, 0, sizeof(s));
    for (int m = 0; m < 2; m++) {
        for (int j = 0; j < 4; j++) { AA(&s, m, -1 - j) = cv[j]; EE(&s, m, -1 - j) = cv[4 + j]; }
        for (int i = 0; i < 16; i++) s.W[m][i] = (m == 0) ? mx[i] : my[i];
    }
    for (int r = 0; r < 18; r++) { if (r >= 16) sched_r(&s, r); step_r(&s, r); }
    return s;
}

static const u32 MA_M[6] = {0x40000000, 0, 0, 0, 0, 0};
static const u32 MA_V[6] = {0x40000000, 0, 0, 0, 0, 0};
static const u32 MA_D[6] = {0x40000000, 0, 0, 0, 0, 0};
static const u32 ME_M[6] = {0x80829c01, 0x00080020, 0x03010000, 0, 0x40000000, 0x40000000};
static const u32 ME_V[6] = {0x00020000, 0x00080000, 0x03010000, 0, 0x40000000, 0x00000000};
static const u32 ME_D[6] = {0x00000000, 0x00080020, 0x03010000, 0, 0x40000000, 0x00000000};

static inline int check_lin18(const St *s, u32 ax, u32 ex) {
    u32 a17 = AA(s,0,17), e17 = EE(s,0,17);
    if ((((a17 >> 16) ^ (ax >> 16)) & 1) != 0) return 0;
    if ((((a17 >> 24) ^ (ax >> 24)) & 1) != 0) return 0;
    if ((((a17 >> 26) ^ (ax >> 26)) & 1) != 0) return 0;
    if ((((a17 >> 30) ^ (ax >> 30)) & 1) != 0) return 0;
    if ((((ax >> 10) ^ (a17 >> 21)) & 1) != 0) return 0;
    if ((((ax >> 7) ^ (ax >> 19)) & 1) != 1) return 0;
    if ((((ax >> 9) ^ (ax >> 18)) & 1) != 1) return 0;
    if ((((e17 >> 5) ^ (ex >> 5)) & 1) != 0) return 0;
    if ((((e17 >> 19) ^ (ex >> 19)) & 1) != 0) return 0;
    return 1;
}

typedef struct {
    int si;
    u64 seed;
    double log_pref, q_lin;
    u64 succ, prop;
} SeedJob;

static void *run_seed_thr(void *arg) {
    SeedJob *jb = (SeedJob *)arg;
    const int N = 1024;
    Rng rng; seed_rng(&rng, jb->seed);
    St *cur = (St *)malloc(N * sizeof(St)), *nx = (St *)malloc(N * sizeof(St));
    for (int i = 0; i < N; i++) cur[i] = g_st_start;
    double lv[6] = {0};
    u32 *p_CE0 = (u32 *)malloc(N*4), *p_CE1 = (u32 *)malloc(N*4);
    u32 *p_CA0 = (u32 *)malloc(N*4), *p_CA1 = (u32 *)malloc(N*4), *p_dsch = (u32 *)malloc(N*4);

    for (int r = 18; r <= 23; r++) {
        int ri = r - 18;
        for (int i = 0; i < N; i++) {
            St *s = &cur[i];
            u32 dsch = (s1(s->W[1][r-2]) + s->W[1][r-7] + s0(s->W[1][r-15]) + s->W[1][r-16])
                     - (s1(s->W[0][r-2]) + s->W[0][r-7] + s0(s->W[0][r-15]) + s->W[0][r-16]);
            p_dsch[i] = dsch;
            u32 T1_0 = EE(s,0,r-4) + S1(EE(s,0,r-1)) + CH(EE(s,0,r-1),EE(s,0,r-2),EE(s,0,r-3)) + K[r];
            u32 T1_1 = EE(s,1,r-4) + S1(EE(s,1,r-1)) + CH(EE(s,1,r-1),EE(s,1,r-2),EE(s,1,r-3)) + K[r];
            u32 T2_0 = S0(AA(s,0,r-1)) + MAJ(AA(s,0,r-1),AA(s,0,r-2),AA(s,0,r-3));
            u32 T2_1 = S0(AA(s,1,r-1)) + MAJ(AA(s,1,r-1),AA(s,1,r-2),AA(s,1,r-3));
            p_CE0[i] = AA(s,0,r-4) + T1_0; p_CE1[i] = AA(s,1,r-4) + T1_1 + dsch;
            p_CA0[i] = T1_0 + T2_0;        p_CA1[i] = T1_1 + T2_1 + dsch;
        }
        int got = 0; u64 tries = 0;
        while (got < N) {
            tries++;
            int idx = (int)(nxt(&rng) % (u64)N);
            if (p_dsch[idx] != 0) continue;
            u32 ex = (r32(&rng) & ~ME_M[ri]) | ME_V[ri];
            u32 wx = ex - p_CE0[idx], ey = p_CE1[idx] + wx;
            if ((ex ^ ey) != ME_D[ri]) continue;
            u32 ax = p_CA0[idx] + wx, ay = p_CA1[idx] + wx;
            if ((ax & MA_M[ri]) != MA_V[ri] || (ax ^ ay) != MA_D[ri]) continue;
            if (r == 18 && !check_lin18(&cur[idx], ax, ex)) continue;
            if (r < 23) {
                int nr = r + 1; St *s = &cur[idx];
                u32 dsch_nx = (s1(s->W[1][nr-2]) + s->W[1][nr-7] + s0(s->W[1][nr-15]) + s->W[1][nr-16])
                            - (s1(s->W[0][nr-2]) + s->W[0][nr-7] + s0(s->W[0][nr-15]) + s->W[0][nr-16]);
                if (dsch_nx != 0) continue;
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
        lv[ri] = log2((double)(N - 1) / (double)(tries - 1)) - (double)__builtin_popcount(ME_M[ri]);
        St *tmp = cur; cur = nx; nx = tmp;
    }
    free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1); free(p_dsch);

    u64 prop = (u64)N * 2048ULL, succ = 0;
    for (u64 k = 0; k < prop; k++) {
        St s = cur[k % (u64)N];
        u32 w8 = pat8[nxt(&rng) % (u64)n_pat8] | (r32(&rng) & ~MASK8);
        u32 w9 = pat9[nxt(&rng) % (u64)n_pat9] | (r32(&rng) & ~MASK9);
        u32 w10 = g_elig_w10[nxt(&rng) % g_n_elig_w10];
        s.W[0][8] = w8; s.W[1][8] = w8 + D8;
        s.W[0][9] = w9; s.W[1][9] = w9 + D9;
        s.W[0][10] = w10; s.W[1][10] = w10 + D10;
        for (int r = 24; r < 39; r++) { sched_r(&s, r); step_r(&s, r); }
        int eq = 1;
        for (int i = 35; i < 39; i++)
            if (AA(&s,0,i) != AA(&s,1,i) || EE(&s,0,i) != EE(&s,1,i)) { eq = 0; break; }
        succ += (u64)eq;
    }
    jb->log_pref = lv[0]+lv[1]+lv[2]+lv[3]+lv[4]+lv[5];
    jb->succ = succ; jb->prop = prop;
    jb->q_lin = (succ > 0) ? (exp2(jb->log_pref) * ((double)succ / (double)prop)) : 0.0;
    free(cur); free(nx);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 10) {
        fprintf(stderr, "Usage: %s E17 E16 E15 E14 E13 E12 E11 v* expected_T\n", argv[0]);
        return 1;
    }
    u32 e17=(u32)strtoul(argv[1],NULL,16), e16=(u32)strtoul(argv[2],NULL,16);
    u32 e15=(u32)strtoul(argv[3],NULL,16), e14=(u32)strtoul(argv[4],NULL,16);
    u32 e13=(u32)strtoul(argv[5],NULL,16), e12=(u32)strtoul(argv[6],NULL,16);
    u32 e11=(u32)strtoul(argv[7],NULL,16), vt =(u32)strtoul(argv[8],NULL,16);
    u64 expT = strtoull(argv[9], NULL, 10);

    const u32 CV_V2[8] = {0xaa79ff87,0x65c5bb49,0xd0a84bfd,0x90ccc398,0xfac64fb6,0x4ff7998a,0xb1af5ec5,0xaa1ed4d5};
    const u32 MX_V2[16] = {0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
                           0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0};
    u32 MY_V2[16];
    for (int i = 0; i < 16; i++) MY_V2[i] = MX_V2[i] + DL[i];
    g_st_start = build_start(CV_V2, MX_V2, MY_V2);

    /* Derive exact A[7..13], W[11..17], c6, g10 from FixedV2 + E[11..17] */
    u32 A0[22], E0[22], W0[18];
    for (int i = 0; i < 22; i++) { A0[i] = g_st_start.A[0][i]; E0[i] = g_st_start.E[0][i]; }
    E0[17]=e17; E0[16]=e16; E0[15]=e15; E0[14]=e14; E0[13]=e13; E0[12]=e12; E0[11]=e11;
    for (int idx = 17; idx >= 11; idx--)
        A0[idx-4] = E0[idx] - A0[idx] + S0(A0[idx-1]) + MAJ(A0[idx-1], A0[idx-2], A0[idx-3]);
    for (int r = 11; r <= 17; r++) {
        int i = r + 4;
        W0[r] = E0[i] - A0[i-4] - E0[i-4] - S1(E0[i-1]) - CH(E0[i-1], E0[i-2], E0[i-3]) - K[r];
    }
    const u32 DW[7] = {0x0601dcd4u, 0xffefe800u, 0u, 0u, 0u, 0xf7801000u, 0xc0000000u};
    for (int k = 0; k < 7; k++) { g_st_start.W[0][11+k] = W0[11+k]; g_st_start.W[1][11+k] = W0[11+k] + DW[k]; }

    g_a8 = A0[8]; g_a7 = A0[7]; g_e12 = E0[12]; g_e11 = E0[11];
    g_c6 = A0[10] - S0(A0[9]) - MAJ(A0[9], A0[8], A0[7]);
    g_g10 = E0[14] - A0[10] - g_c6 - S1(E0[13]) - CH(E0[13], E0[12], E0[11]) - K[10];
    g_vt = vt;

    init_tables();
    printf("Spine E15..11=%08x %08x %08x %08x %08x | v*=%08x | exact |T|=%llu (expect %llu)\n",
           e15, e14, e13, e12, e11, vt, (unsigned long long)g_n_elig_w10, (unsigned long long)expT);
    if (g_n_elig_w10 != expT) { fprintf(stderr, "FATAL: |T| mismatch!\n"); return 1; }

    pthread_t th[8];
    SeedJob jb[8];
    for (int si = 0; si < 8; si++) {
        jb[si].si = si; jb[si].seed = 1001ULL + (u64)si;
        pthread_create(&th[si], NULL, run_seed_thr, &jb[si]);
    }
    for (int si = 0; si < 8; si++) pthread_join(th[si], NULL);

    double mean = 0;
    for (int si = 0; si < 8; si++) {
        printf("  seed=%llu | pref=%.3f | hits=%llu/%llu (%.3f) | q_lin=%.6e (log2=%.4f)\n",
               (unsigned long long)jb[si].seed, jb[si].log_pref, (unsigned long long)jb[si].succ,
               (unsigned long long)jb[si].prop, jb[si].succ ? log2((double)jb[si].succ/(double)jb[si].prop) : -999.0,
               jb[si].q_lin, jb[si].q_lin > 0 ? log2(jb[si].q_lin) : -999.0);
        mean += jb[si].q_lin;
    }
    mean /= 8.0;
    double var = 0;
    for (int si = 0; si < 8; si++) var += (jb[si].q_lin - mean) * (jb[si].q_lin - mean);
    double sd = sqrt(var / 7.0);
    double lcb99 = mean - 2.99795 * sd / sqrt(8.0);
    double prefix_l2 = log2(9.0/128.0) + log2(65.0/4096.0) + log2((double)g_n_elig_w10 / 4294967296.0);
    printf("==> 8-SEED MATCHED SMC SUMMARY (|T| = %llu = 2^%.5f):\n",
           (unsigned long long)g_n_elig_w10, log2((double)g_n_elig_w10));
    printf("    p_prefix = 2^%.6f | p_tail mean = 2^%.4f (99%% LCB = 2^%.4f)\n",
           prefix_l2, log2(mean), log2(lcb99));
    printf("    OUTER-a0 TRIALS    = 2^%.4f (99%% LCB = 2^%.4f)\n",
           -(prefix_l2 + log2(mean)), -(prefix_l2 + log2(lcb99)));
    printf("    WORST-CASE (B=16)  = 2^%.4f (99%% LCB = 2^%.4f)\n\n",
           -(prefix_l2 + log2(mean)) + log2(3136.0), -(prefix_l2 + log2(lcb99)) + log2(3136.0));
    free(g_elig_w10);
    return 0;
}
