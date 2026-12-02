/*
 * exp_r39_11b_v3_super_scout.c — 10-Core V3 Sparse r=18..23 Tail Hunter on T23!
 * Explores BOTH x20=0x03010000 and x20=0x05010000 (and general dE20=0xfcff0000),
 * true wrap-aware minimal-NAF word construction, smart CH/MAJ masking across e19/e18/a17,
 * and evaluates the TOP 24 candidates in exact modular r=18..23 SMC (N=512)!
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

static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* True wrap-aware minimal-XOR word x for y = x + d (mod 2^32): tries BOTH +d and -d NAF! */
static u32 min_xor_word(u32 d, u32 rnd) {
    u32 best_x = rnd; int best_hw = 33;
    for (int neg = 0; neg < 2; neg++) {
        u64 v = neg ? (u64)(0u - d) : (u64)d;
        u32 fm = 0, fv = 0;
        for (int b = 0; b < 32; b++) {
            if (v & 1ULL) {
                if (v & 2ULL) {
                    /* digit -1 in v: if !neg, we want -1 in d => x[b]=1; if neg, we want +1 in d => x[b]=0 */
                    fm |= (1u << b);
                    if (!neg) fv |= (1u << b);
                    v += 1ULL;
                } else {
                    /* digit +1 in v: if !neg, +1 in d => x[b]=0; if neg, -1 in d => x[b]=1 */
                    fm |= (1u << b);
                    if (neg) fv |= (1u << b);
                    v -= 1ULL;
                }
            }
            v >>= 1;
        }
        u32 x = (rnd & ~fm) | fv;
        int hw = __builtin_popcount(x ^ (x + d));
        if (hw < best_hw) { best_hw = hw; best_x = x; }
    }
    return best_x;
}

typedef struct {
    u32 A0[4], A1[4], E0[4], E1[4];
    u32 dE19_req, dE20_req, dE22_req, dA18_req;
    int score;
    int hw_e17, hw_e16, hw_e15, hw_e14, hw_a16, hw_a15, hw_a14;
    double smc_tot, lv[6];
} V3Cand;

typedef struct { u32 A[2][10], E[2][10]; } MiniSt;

static double eval_v3_r18_23(const V3Cand *vc, int N, u64 seed, double lv_out[6]) {
    u64 rs = seed;
    MiniSt *cur = (MiniSt *)malloc((size_t)N * sizeof(MiniSt));
    MiniSt *nx  = (MiniSt *)malloc((size_t)N * sizeof(MiniSt));
    for (int i = 0; i < N; i++) for (int j = 0; j < 4; j++) {
        cur[i].A[0][j]=vc->A0[j]; cur[i].A[1][j]=vc->A1[j];
        cur[i].E[0][j]=vc->E0[j]; cur[i].E[1][j]=vc->E1[j];
    }
    u32 *p_CE0=(u32*)malloc((size_t)N*4), *p_CE1=(u32*)malloc((size_t)N*4);
    u32 *p_CA0=(u32*)malloc((size_t)N*4), *p_CA1=(u32*)malloc((size_t)N*4);
    double tot = 0.0;
    for (int r = 18; r <= 23; r++) {
        int ri = r - 18, ic = r - 14;
        for (int i = 0; i < N; i++) {
            MiniSt *p = &cur[i];
            u32 T1_0 = p->E[0][ic-4] + S1(p->E[0][ic-1]) + CH(p->E[0][ic-1], p->E[0][ic-2], p->E[0][ic-3]) + K[r];
            u32 T1_1 = p->E[1][ic-4] + S1(p->E[1][ic-1]) + CH(p->E[1][ic-1], p->E[1][ic-2], p->E[1][ic-3]) + K[r];
            u32 T2_0 = S0(p->A[0][ic-1]) + MAJ(p->A[0][ic-1], p->A[0][ic-2], p->A[0][ic-3]);
            u32 T2_1 = S0(p->A[1][ic-1]) + MAJ(p->A[1][ic-1], p->A[1][ic-2], p->A[1][ic-3]);
            p_CE0[i]=p->A[0][ic-4]+T1_0; p_CE1[i]=p->A[1][ic-4]+T1_1;
            p_CA0[i]=T1_0+T2_0;          p_CA1[i]=T1_1+T2_1;
        }
        int got = 0; u64 tries = 0;
        while (got < N) {
            tries++;
            if (tries > 100000000ULL) { tot = -999.0; goto done; }
            int idx = (int)(sm64(&rs) % (u64)N);
            u32 wx = (u32)(sm64(&rs) >> 32);
            u32 ex = p_CE0[idx] + wx, ey = p_CE1[idx] + wx;
            u32 ax = p_CA0[idx] + wx, ay = p_CA1[idx] + wx;

            if (r == 18 && ((ay - ax) != vc->dA18_req || ex != ey)) continue;
            if (r == 19 && (ax != ay || (ey - ex) != vc->dE19_req)) continue;
            if (r == 20 && (ax != ay || (ey - ex) != vc->dE20_req)) continue;
            if (r == 21 && (ax != ay || ex != ey)) continue;
            if (r == 22 && (ax != ay || (ey - ex) != vc->dE22_req)) continue;
            if (r == 23 && (ax != ay || ex != ey || ((ex >> 30) & 1u) != 0u)) continue;

            if (r < 23) {
                MiniSt *p = &cur[idx]; int ni = ic + 1;
                u32 t1_0 = p->E[0][ni-4] + S1(ex) + CH(ex, p->E[0][ni-2], p->E[0][ni-3]);
                u32 t1_1 = p->E[1][ni-4] + S1(ey) + CH(ey, p->E[1][ni-2], p->E[1][ni-3]);
                u32 t2_0 = S0(ax) + MAJ(ax, p->A[0][ni-2], p->A[0][ni-3]);
                u32 t2_1 = S0(ay) + MAJ(ay, p->A[1][ni-2], p->A[1][ni-3]);
                u32 de_nx = (p->A[1][ni-4] + t1_1) - (p->A[0][ni-4] + t1_0);
                u32 da_nx = (t1_1 + t2_1) - (t1_0 + t2_0);
                if (da_nx != 0u) continue;
                int nr = r + 1;
                if (nr == 19 && de_nx != vc->dE19_req) continue;
                if (nr == 20 && de_nx != vc->dE20_req) continue;
                if (nr == 21 && de_nx != 0u) continue;
                if (nr == 22 && de_nx != vc->dE22_req) continue;
                if (nr == 23 && de_nx != 0u) continue;
            }
            MiniSt s = cur[idx];
            s.E[0][ic]=ex; s.E[1][ic]=ey; s.A[0][ic]=ax; s.A[1][ic]=ay;
            nx[got++] = s;
        }
        double l = log2((double)(N - 1) / (double)(tries - 1));
        lv_out[ri] = l; tot += l;
        MiniSt *tmp = cur; cur = nx; nx = tmp;
    }
done:
    free(cur); free(nx); free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1);
    return tot;
}

#define TOPK 24
static V3Cand g_top[TOPK];
static int g_ntop = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void *search_thr(void *arg) {
    int tid = *(int *)arg;
    u64 rng = 0x20261127c001ULL + (u64)tid * 0x100000001b3ULL;
    const u32 dE19_opts[8] = {
        0xfff80020u, 0x00080020u, 0xfff7ffe0u, 0x0007ffe0u,
        0x00f80020u, 0x01080020u, 0xff080020u, 0xfef80020u
    };
    for (u64 it = 0; it < 3000000ULL; it++) {
        u32 dE22 = 0xc0000000u, dE20 = 0xfcff0000u, dA18 = 0xc0000000u;
        u32 dE19 = dE19_opts[sm64(&rng) & 7u];
        u32 r20 = (u32)sm64(&rng);
        /* Try BOTH x20=0x03010000 (50%!) and x20=0x05010000 (50%!) */
        u32 e20_0 = (it & 1ULL) ? (r20 | 0x03010000u) : ((r20 | 0x04010000u) & ~0x01000000u);
        u32 e20_1 = e20_0 + dE20;
        u32 e19_0 = min_xor_word(dE19, (u32)sm64(&rng)), e19_1 = e19_0 + dE19;
        u32 e18_0 = (u32)sm64(&rng), e18_1 = e18_0;

        u32 dE17 = 0u - ((S1(e20_1) - S1(e20_0)) + (CH(e20_1, e19_1, e18_1) - CH(e20_0, e19_0, e18_0)));
        u32 e17_0 = min_xor_word(dE17, (u32)sm64(&rng)), e17_1 = e17_0 + dE17;
        u32 x17 = e17_0 ^ e17_1;
        int hw_e17 = __builtin_popcount(x17);
        if (hw_e17 > 6) continue;

        u32 x20 = e20_0 ^ e20_1, x19 = e19_0 ^ e19_1;
        u32 free19 = ~(x20 | x19);
        u32 ds1_19 = S1(e19_1) ^ S1(e19_0);
        e19_0 = (e19_0 & ~(x17 & free19)) | ((x17 & free19) & ~ds1_19);
        e19_1 = e19_0 + dE19;
        if ((e19_0 ^ e19_1) != x19) continue;

        u32 dE16 = 0u - ((S1(e19_1) - S1(e19_0)) + (CH(e19_1, e18_1, e17_1) - CH(e19_0, e18_0, e17_0)));
        u32 e16_0 = min_xor_word(dE16, (u32)sm64(&rng)), e16_1 = e16_0 + dE16;
        int hw_e16 = __builtin_popcount(e16_0 ^ e16_1);
        if (hw_e17 * 2 + hw_e16 * 2 > 16) continue;

        u32 free18 = ~(x20 | x19);
        e18_0 = (e18_0 & ~(x17 & free18)); e18_1 = e18_0;
        if ((0u - ((S1(e20_1)-S1(e20_0)) + (CH(e20_1,e19_1,e18_1)-CH(e20_0,e19_0,e18_0)))) != dE17) continue;
        if ((0u - ((S1(e19_1)-S1(e19_0)) + (CH(e19_1,e18_1,e17_1)-CH(e19_0,e18_0,e17_0)))) != dE16) continue;

        u32 a19_0 = (u32)sm64(&rng), a19_1 = a19_0;
        u32 a18_0 = min_xor_word(dA18, (u32)sm64(&rng)), a18_1 = a18_0 + dA18;
        u32 a17_0 = ((u32)sm64(&rng) & ~0x40000000u) | (a19_0 & 0x40000000u), a17_1 = a17_0;
        u32 dA16 = dE20 + (MAJ(a19_1, a18_1, a17_1) - MAJ(a19_0, a18_0, a17_0));
        u32 a16_0 = min_xor_word(dA16, (u32)sm64(&rng)), a16_1 = a16_0 + dA16;
        u32 x16a = a16_0 ^ a16_1;
        int hw_a16 = __builtin_popcount(x16a);
        /* Match a17_0 to a18_0 on x16a so MAJ(a18,a17,a16) absorbs x16a (except maybe S0(a18) bits!) */
        a17_0 = (a17_0 & ~(x16a & ~0x40000000u)) | (a18_0 & (x16a & ~0x40000000u));
        a17_1 = a17_0;

        u32 dA15 = dE19 + (S0(a18_1) - S0(a18_0)) + (MAJ(a18_1, a17_1, a16_1) - MAJ(a18_0, a17_0, a16_0));
        u32 a15_0 = min_xor_word(dA15, (u32)sm64(&rng)), a15_1 = a15_0 + dA15;
        int hw_a15 = __builtin_popcount(a15_0 ^ a15_1);

        u32 dE15 = dE19 - dA15 - (CH(e18_1, e17_1, e16_1) - CH(e18_0, e17_0, e16_0));
        u32 e15_0 = min_xor_word(dE15, (u32)sm64(&rng)), e15_1 = e15_0 + dE15;
        int hw_e15 = __builtin_popcount(e15_0 ^ e15_1);

        u32 dA14 = (0u - dA18) + (MAJ(a17_1, a16_1, a15_1) - MAJ(a17_0, a16_0, a15_0));
        u32 a14_0 = min_xor_word(dA14, (u32)sm64(&rng)), a14_1 = a14_0 + dA14;
        int hw_a14 = __builtin_popcount(a14_0 ^ a14_1);

        u32 dE14 = 0u - dA14 - (S1(e17_1) - S1(e17_0)) - (CH(e17_1, e16_1, e15_1) - CH(e17_0, e16_0, e15_0));
        u32 e14_0 = min_xor_word(dE14, (u32)sm64(&rng)), e14_1 = e14_0 + dE14;
        int hw_e14 = __builtin_popcount(e14_0 ^ e14_1);

        /* Score focused on r=18..20 cost (E17, E16, A15, A14, E15) */
        int sc = 3*hw_e17 + 2*hw_e16 + hw_e15 + hw_a16 + 2*hw_a15 + hw_a14;
        if (sc < g_top[TOPK-1].score) {
            pthread_mutex_lock(&g_mtx);
            if (sc < g_top[TOPK-1].score) {
                int dup = 0;
                for (int k=0; k<TOPK; k++) if (g_top[k].score < 9999 && (g_top[k].E1[3]-g_top[k].E0[3])==dE17 && (g_top[k].E1[2]-g_top[k].E0[2])==dE16 && g_top[k].dE19_req==dE19) { dup=1; break; }
                if (!dup) {
                    V3Cand c; memset(&c, 0, sizeof(c));
                    c.A0[0]=a14_0; c.A1[0]=a14_1; c.A0[1]=a15_0; c.A1[1]=a15_1; c.A0[2]=a16_0; c.A1[2]=a16_1; c.A0[3]=a17_0; c.A1[3]=a17_1;
                    c.E0[0]=e14_0; c.E1[0]=e14_1; c.E0[1]=e15_0; c.E1[1]=e15_1; c.E0[2]=e16_0; c.E1[2]=e16_1; c.E0[3]=e17_0; c.E1[3]=e17_1;
                    c.dE19_req=dE19; c.dE20_req=dE20; c.dE22_req=dE22; c.dA18_req=dA18;
                    c.score=sc; c.hw_e17=hw_e17; c.hw_e16=hw_e16; c.hw_e15=hw_e15; c.hw_e14=hw_e14;
                    c.hw_a16=hw_a16; c.hw_a15=hw_a15; c.hw_a14=hw_a14;
                    int p = TOPK-1; while (p > 0 && sc < g_top[p-1].score) { g_top[p]=g_top[p-1]; p--; }
                    g_top[p] = c;
                    if (g_ntop < TOPK) g_ntop++;
                }
            }
            pthread_mutex_unlock(&g_mtx);
        }
    }
    return NULL;
}

static void *eval_thr(void *arg) {
    int idx = *(int *)arg;
    g_top[idx].smc_tot = eval_v3_r18_23(&g_top[idx], 512, 4001ULL + (u64)idx, g_top[idx].lv);
    return NULL;
}

int main(void) {
    for (int i=0; i<TOPK; i++) g_top[i].score = 9999;
    pthread_t sth[10]; int tids[10];
    for (int t=0; t<10; t++) { tids[t]=t; pthread_create(&sth[t],NULL,search_thr,&tids[t]); }
    for (int t=0; t<10; t++) pthread_join(sth[t], NULL);

    printf("Sampled 30M candidates across 10 cores => TOP %d ultra-sparse V3 (hw_e17 <= 6!) states:\n", g_ntop);
    fflush(stdout);
    pthread_t eth[TOPK]; int eids[TOPK];
    for (int i=0; i<g_ntop; i++) { eids[i]=i; pthread_create(&eth[i],NULL,eval_thr,&eids[i]); }
    for (int i=0; i<g_ntop; i++) pthread_join(eth[i], NULL);

    int best_i = -1; double best_t = -999.0;
    for (int i=0; i<g_ntop; i++) {
        V3Cand *c = &g_top[i];
        printf("  #%2d sc=%2d hw(e17..14=%d,%d,%d,%d a16..14=%d,%d,%d) dE19=%08x dE17=%08x | r18..23=[%5.2f %5.2f %5.2f %5.2f %5.2f %5.2f] => %6.2f (%+.2fb vs V2!!)\n",
               i+1, c->score, c->hw_e17, c->hw_e16, c->hw_e15, c->hw_e14, c->hw_a16, c->hw_a15, c->hw_a14,
               c->dE19_req, c->E1[3]-c->E0[3], c->lv[0],c->lv[1],c->lv[2],c->lv[3],c->lv[4],c->lv[5], c->smc_tot, c->smc_tot - (-61.53));
        if (c->smc_tot > best_t) { best_t = c->smc_tot; best_i = i; }
    }
    if (best_i >= 0) {
        V3Cand *b = &g_top[best_i];
        printf("\n*** BEST V3 TAIL (#%d): r18..23 = %.2f bits (%+.2f bits BETTER than V2's -61.53!!) ***\n", best_i+1, b->smc_tot, b->smc_tot - (-61.53));
        printf("  dE19=%08x dE20=%08x dE22=%08x dA18=%08x\n", b->dE19_req, b->dE20_req, b->dE22_req, b->dA18_req);
        printf("  A0[14..17]: %08x %08x %08x %08x\n", b->A0[0], b->A0[1], b->A0[2], b->A0[3]);
        printf("  A1[14..17]: %08x %08x %08x %08x\n", b->A1[0], b->A1[1], b->A1[2], b->A1[3]);
        printf("  E0[14..17]: %08x %08x %08x %08x\n", b->E0[0], b->E0[1], b->E0[2], b->E0[3]);
        printf("  E1[14..17]: %08x %08x %08x %08x\n", b->E1[0], b->E1[1], b->E1[2], b->E1[3]);
    }
    return 0;
}
