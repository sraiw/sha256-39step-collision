/* c101_matched_w11_w10_smc.c (R02 & R07):
 * Fresh, fully seeded, self-contained SMC replication (8 disclosed seeds 1001..1008)
 * comparing:
 *   (A) V2 reference surrogate (W11=0x00a467b3, W10=0xdd603088)
 *   (B) Matched optimized surrogate (W11=0x39a067b1, W10 sampled uniformly from the
 *       exact 172,800 eligible a2 values satisfying v(a2)=0x37e9dfbe, e6_b30=0, F10).
 * Zero-hit terminal counts contribute 0.0 in linear space (no 2^-99 substitution).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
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

static const u32 D8 = 0x40000000u, T8 = 0x087ff000u;
static const u32 D9 = 0xf7801000u, T9 = 0x03010000u;
static const u32 D10 = 0xc0000000u, T10 = 0x087ff000u;
static const u32 D11 = 0x0601dcd4u;
static const u32 MASK8 = 0xCC19E60Cu, MASK9 = 0xF9983C0Fu;

static inline int inF8(u32 w) { return (s0(w + D8) - s0(w)) == T8; }
static inline int inF9(u32 w) { return (s0(w + D9) - s0(w)) == T9; }
static inline int inF10(u32 w) { return (s0(w + D10) - s0(w)) == T10; }

static u32 pat8[2048], pat9[4096];
static int n_pat8 = 0, n_pat9 = 0;

/* Exact 172,800 eligible W[10] values for winner E11=0xbf648616, v_target=0x37e9dfbe */
static u32 g_elig_w10[200000];
static int g_n_elig_w10 = 0;

static void init_tables(u32 w10_const) {
    u32 sub = 0;
    do { if (inF8(sub)) pat8[n_pat8++] = sub; sub = (sub - MASK8) & MASK8; } while (sub != 0);
    sub = 0;
    do { if (inF9(sub)) pat9[n_pat9++] = sub; sub = (sub - MASK9) & MASK9; } while (sub != 0);

    /* Bit-DP DFS enumerating all exact 786,432 (v=v*, b30=0) solutions and filtering F10 */
    const u32 a8 = 0x972ee2f4u, a7 = 0xec233c16u, e12 = 0x85dbb23du, e11 = 0xbf648616u;
    const u32 c6 = 0x42a13e52u, vt = 0x37e9dfbeu;
    uint8_t reach[33][4];
    memset(reach, 0, sizeof(reach));
    for (int st = 0; st < 4; st++) reach[32][st] = 1;
    for (int b = 31; b >= 0; b--) {
        int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, vb=(vt>>b)&1;
        for (int cc = 0; cc < 2; cc++) for (int bv = 0; bv < 2; bv++) {
            for (int a2b = 0; a2b < 2; a2b++) {
                int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                if (b == 30 && e10b != 0) continue;
                int mb = (a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb = (e12b&e11b)^((1^e12b)&e10b);
                int diff = mb - chb - bv;
                if ((diff & 1) != vb) continue;
                int nbv = diff < 0 ? 1 : 0;
                if (reach[b+1][ncc*2 + nbv]) reach[b][cc*2 + bv] = 1;
            }
        }
    }
    /* Iterative BFS/DFS over 32 bits */
    typedef struct { u32 a2; uint8_t st; } Node;
    Node *cur = (Node *)malloc(800000 * sizeof(Node));
    Node *nxt_n = (Node *)malloc(800000 * sizeof(Node));
    int nc = 1; cur[0] = (Node){0u, 0};
    for (int b = 0; b < 32; b++) {
        int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, vb=(vt>>b)&1;
        int nn = 0;
        for (int i = 0; i < nc; i++) {
            int cc = cur[i].st >> 1, bv = cur[i].st & 1;
            for (int a2b = 0; a2b < 2; a2b++) {
                int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                if (b == 30 && e10b != 0) continue;
                int mb = (a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb = (e12b&e11b)^((1^e12b)&e10b);
                int diff = mb - chb - bv;
                if ((diff & 1) != vb) continue;
                int nbv = diff < 0 ? 1 : 0;
                if (reach[b+1][ncc*2 + nbv]) {
                    nxt_n[nn++] = (Node){ cur[i].a2 | ((u32)a2b << b), (uint8_t)(ncc*2 + nbv) };
                }
            }
        }
        Node *tmp = cur; cur = nxt_n; nxt_n = tmp; nc = nn;
    }
    for (int i = 0; i < nc; i++) {
        u32 w10 = w10_const - cur[i].a2;
        if (inF10(w10)) g_elig_w10[g_n_elig_w10++] = w10;
    }
    free(cur); free(nxt_n);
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

static void run_smc_experiment(const char *label, St start_st, int use_elig_w10, int N, const uint64_t *seeds, int n_seeds) {
    St *cur = (St *)malloc(N * sizeof(St));
    St *nx  = (St *)malloc(N * sizeof(St));
    double lin_vals[32];
    int n_ok = 0;

    printf("=== SMC EXPERIMENT: %s (N=%d, %d seeds) ===\n", label, N, n_seeds);
    for (int si = 0; si < n_seeds; si++) {
        uint64_t sd = seeds[si];
        seed_rng(sd);
        for (int i = 0; i < N; i++) cur[i] = start_st;
        double lv[7] = {0};
        int stalled = 0;

        for (int r = 18; r <= 23; r++) {
            int ri = r - 18;
            u32 *p_CE0 = (u32 *)malloc(N * sizeof(u32));
            u32 *p_CE1 = (u32 *)malloc(N * sizeof(u32));
            u32 *p_CA0 = (u32 *)malloc(N * sizeof(u32));
            u32 *p_CA1 = (u32 *)malloc(N * sizeof(u32));
            u32 *p_dsch = (u32 *)malloc(N * sizeof(u32));
            for (int i = 0; i < N; i++) {
                St *s = &cur[i];
                u32 dsch = (s1(s->W[1][r-2]) + s->W[1][r-7] + s0(s->W[1][r-15]) + s->W[1][r-16])
                         - (s1(s->W[0][r-2]) + s->W[0][r-7] + s0(s->W[0][r-15]) + s->W[0][r-16]);
                p_dsch[i] = dsch;
                u32 T1_0 = EE(s,0,r-4) + S1(EE(s,0,r-1)) + CH(EE(s,0,r-1),EE(s,0,r-2),EE(s,0,r-3)) + K[r];
                u32 T1_1 = EE(s,1,r-4) + S1(EE(s,1,r-1)) + CH(EE(s,1,r-1),EE(s,1,r-2),EE(s,1,r-3)) + K[r];
                u32 T2_0 = S0(AA(s,0,r-1)) + MAJ(AA(s,0,r-1),AA(s,0,r-2),AA(s,0,r-3));
                u32 T2_1 = S0(AA(s,1,r-1)) + MAJ(AA(s,1,r-1),AA(s,1,r-2),AA(s,1,r-3));
                p_CE0[i] = AA(s,0,r-4) + T1_0;
                p_CE1[i] = AA(s,1,r-4) + T1_1 + dsch;
                p_CA0[i] = T1_0 + T2_0;
                p_CA1[i] = T1_1 + T2_1 + dsch;
            }
            int got = 0;
            uint64_t tries = 0;
            while (got < N) {
                tries++;
                if (tries > 500000000ULL) { stalled = r; break; }
                int idx = (int)(nxt() % N);
                if (p_dsch[idx] != 0) continue;
                u32 ex = (r32() & ~ME_M[ri]) | ME_V[ri];
                u32 wx = ex - p_CE0[idx];
                u32 ey = p_CE1[idx] + wx;
                if ((ex ^ ey) != ME_D[ri]) continue;
                u32 ax = p_CA0[idx] + wx;
                u32 ay = p_CA1[idx] + wx;
                if ((ax & MA_M[ri]) != MA_V[ri] || (ax ^ ay) != MA_D[ri]) continue;
                if (r == 18 && !check_lin18(&cur[idx], ax, ex)) continue;
                if (r < 23) {
                    int nr = r + 1;
                    St *s = &cur[idx];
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
                EE(&s,0,r) = ex; EE(&s,1,r) = ey;
                AA(&s,0,r) = ax; AA(&s,1,r) = ay;
                nx[got++] = s;
            }
            free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1); free(p_dsch);
            if (stalled) break;
            int nf = __builtin_popcount(ME_M[ri]);
            lv[ri] = log2((double)(N - 1) / (double)(tries - 1)) - (double)nf;
            St *tmp = cur; cur = nx; nx = tmp;
        }
        if (stalled) { printf("  seed=%llu STALLED at r=%d\n", (unsigned long long)sd, stalled); continue; }

        int T_rep = 2048;
        uint64_t prop = (uint64_t)N * T_rep, succ = 0;
        for (uint64_t k = 0; k < prop; k++) {
            St s = cur[k % N];
            u32 w8 = pat8[nxt() % n_pat8] | (r32() & ~MASK8);
            u32 w9 = pat9[nxt() % n_pat9] | (r32() & ~MASK9);
            s.W[0][8] = w8; s.W[1][8] = w8 + D8;
            s.W[0][9] = w9; s.W[1][9] = w9 + D9;
            if (use_elig_w10) {
                u32 w10 = g_elig_w10[nxt() % g_n_elig_w10];
                s.W[0][10] = w10; s.W[1][10] = w10 + D10;
            }
            for (int r = 24; r < 39; r++) { sched_r(&s, r); step_r(&s, r); }
            int eq = 1;
            for (int i = 35; i < 39; i++)
                if (AA(&s,0,i) != AA(&s,1,i) || EE(&s,0,i) != EE(&s,1,i)) { eq = 0; break; }
            succ += eq;
        }
        double log_pref = lv[0]+lv[1]+lv[2]+lv[3]+lv[4]+lv[5];
        double q_lin = (succ > 0) ? (exp2(log_pref) * ((double)succ / (double)prop)) : 0.0;
        lin_vals[n_ok++] = q_lin;
        printf("  seed=%llu | pref=%.3f | hits=%llu/%llu (%.3f) | q_lin=%.6e (log2=%.4f)\n",
               (unsigned long long)sd, log_pref, (unsigned long long)succ, (unsigned long long)prop,
               succ ? log2((double)succ / (double)prop) : -999.0, q_lin, q_lin > 0 ? log2(q_lin) : -999.0);
        fflush(stdout);
    }
    double mean = 0.0;
    for (int i = 0; i < n_ok; i++) mean += lin_vals[i];
    mean /= n_ok;
    double var = 0.0;
    for (int i = 0; i < n_ok; i++) var += (lin_vals[i] - mean) * (lin_vals[i] - mean);
    double sd = sqrt(var / (n_ok - 1));
    /* One-sided 99% Student-t critical value for df=7 (n=8): t_{0.99,7} = 2.99795 */
    double lcb99 = mean - 2.99795 * sd / sqrt((double)n_ok);
    printf("==> [%s] n=%d | mean=%.6e (log2=%.4f) | sd=%.6e | approx 99%% t-LCB=%.6e (log2=%.4f)\n\n",
           label, n_ok, mean, log2(mean), sd, lcb99, lcb99 > 0 ? log2(lcb99) : -999.0);
    free(cur); free(nx);
}

int main(void) {
    const u32 CV_V2[8] = {0xaa79ff87,0x65c5bb49,0xd0a84bfd,0x90ccc398,0xfac64fb6,0x4ff7998a,0xb1af5ec5,0xaa1ed4d5};
    const u32 MX_V2[16] = {0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
                           0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0};
    u32 MY_V2[16];
    for (int i = 0; i < 16; i++) MY_V2[i] = MX_V2[i] + DL[i];
    St st_v2 = build_start(CV_V2, MX_V2, MY_V2);

    /* Matched optimized W11=0x39a067b1 (exact step-17 state identical to V2!) */
    St st_opt = st_v2;
    st_opt.W[0][11] = 0x39a067b1u;
    st_opt.W[1][11] = 0x39a067b1u + D11;

    u32 w10_const = (EE(&st_v2,0,10) - AA(&st_v2,0,6)) - 0x42a13e52u - S1(EE(&st_v2,0,9)) - CH(EE(&st_v2,0,9), 0x85dbb23du, 0xbf648616u) - K[10];
    init_tables(w10_const);
    printf("init_tables: n_pat8=%d, n_pat9=%d, n_elig_w10=%d (expected 172800)\n\n", n_pat8, n_pat9, g_n_elig_w10);
    if (g_n_elig_w10 != 172800) { fprintf(stderr, "FAIL: expected 172800 eligible W10!\n"); return 1; }

    const uint64_t seeds[8] = {1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008};
    run_smc_experiment("V2-baseline (W11=00a467b3, W10=fixed)", st_v2, 0, 1024, seeds, 8);
    run_smc_experiment("Matched-Opt (W11=39a067b1, W10=elig172800)", st_opt, 1, 1024, seeds, 8);
    return 0;
}
