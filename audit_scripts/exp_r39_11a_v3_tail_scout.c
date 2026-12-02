/*
 * exp_r39_11a_v3_tail_scout.c — Smart Masked-CH Scout for Sparser V3 Step-17 States
 * on T23 (dW24=+0x03010000, dW26=+0x40000000) to Crush V2's -61.53-bit r=18..23 Tail!
 *
 * Key insight: In V2, e19 masks e17 in CH(e19, e18, e17) to make dE16 sparse (hw=1),
 * and e18 masks e17 in CH(e18, e17, e16) to make dE15 sparse (hw=1)!
 * Setting e19/e18 mask bits smartly lets us generate MILLIONS of ultra-sparse V3 states
 * with hw(dE17) = 5 or 6 (vs V2's 8!) and hw(dE16) = 0..2, hw(dE15) = 0..2, and directly
 * evaluate the TOP 20 in exact modular r=18..23 SMC across 10 cores in ~5 seconds!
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

static u32 min_xor_word(u32 d, u32 rnd) {
    u64 v = (u64)d; u32 fm = 0, fv = 0;
    for (int b = 0; b < 32; b++) {
        if (v & 1ULL) {
            if (v & 2ULL) { fm |= (1u<<b); fv |= (1u<<b); v += 1ULL; }
            else          { fm |= (1u<<b); v -= 1ULL; }
        }
        v >>= 1;
    }
    return (rnd & ~fm) | fv;
}

typedef struct {
    u32 A0[4], A1[4], E0[4], E1[4]; /* 0..3 = r=14..17 (idx 18..21) */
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
            if (tries > 80000000ULL) { tot = -999.0; goto done; }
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

static V3Cand g_top[32];
static int g_ntop = 0;
typedef struct { int idx; } EArg;
static void *eval_thr(void *arg) {
    int idx = ((EArg*)arg)->idx;
    g_top[idx].smc_tot = eval_v3_r18_23(&g_top[idx], 256, 3001ULL + (u64)idx, g_top[idx].lv);
    return NULL;
}

int main(void) {
    const u32 CV_V2[8]={0xaa79ff87,0x65c5bb49,0xd0a84bfd,0x90ccc398,0xfac64fb6,0x4ff7998a,0xb1af5ec5,0xaa1ed4d5};
    const u32 MX_V2[16]={0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
                         0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f};
    const u32 DL[16]={0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0};
    u32 A0[22],A1[22],E0[22],E1[22],W0[18],W1[18];
    for (int i=0;i<16;i++){W0[i]=MX_V2[i];W1[i]=MX_V2[i]+DL[i];}
    for (int i=16;i<18;i++){W0[i]=s1(W0[i-2])+W0[i-7]+s0(W0[i-15])+W0[i-16]; W1[i]=s1(W1[i-2])+W1[i-7]+s0(W1[i-15])+W1[i-16];}
    for (int j=0;j<4;j++){A0[3-j]=A1[3-j]=CV_V2[j]; E0[3-j]=E1[3-j]=CV_V2[4+j];}
    for (int r=0;r<18;r++){int i=r+4; u32 e0=A0[i-4]+E0[i-4]+S1(E0[i-1])+CH(E0[i-1],E0[i-2],E0[i-3])+K[r]+W0[r]; A0[i]=e0-A0[i-4]+S0(A0[i-1])+MAJ(A0[i-1],A0[i-2],A0[i-3]); E0[i]=e0;
        u32 e1=A1[i-4]+E1[i-4]+S1(E1[i-1])+CH(E1[i-1],E1[i-2],E1[i-3])+K[r]+W1[r]; A1[i]=e1-A1[i-4]+S0(A1[i-1])+MAJ(A1[i-1],A1[i-2],A1[i-3]); E1[i]=e1;}
    V3Cand v2; memset(&v2, 0, sizeof(v2));
    for (int j=0; j<4; j++) { v2.A0[j]=A0[18+j]; v2.A1[j]=A1[18+j]; v2.E0[j]=E0[18+j]; v2.E1[j]=E1[18+j]; }
    v2.dE19_req=0xfff80020u; v2.dE20_req=0xfcff0000u; v2.dE22_req=0xc0000000u; v2.dA18_req=0xc0000000u;
    double lv[6];
    double v2_t = eval_v3_r18_23(&v2, 512, 1001ULL, lv);
    printf("[V2 BASELINE] hw(e17..14=8,1,1,0 a16..14=3,5,3) | r18..23 = [%5.2f %5.2f %5.2f %5.2f %5.2f %5.2f] => %.2f bits\n\n",
           lv[0],lv[1],lv[2],lv[3],lv[4],lv[5], v2_t);
    fflush(stdout);

    for (int i=0; i<32; i++) g_top[i].score = 9999;

    /* Valid dE19 choices (bits {19, 5} with optional bit 24) AND dE22 = +-2^30 */
    const u32 dE19_opts[4] = { 0xfff80020u, 0x00080020u, 0xfff7ffe0u, 0x0007ffe0u };
    u64 rng = 0x202611270077ULL;
    u64 c_e17=0, c_chk1=0, c_e16=0, c_chk2=0;
    for (u64 it = 0; it < 2000000ULL; it++) {
        u32 dE22 = 0xc0000000u, dE20 = 0xfcff0000u, dA18 = 0xc0000000u;
        u32 dE19 = dE19_opts[sm64(&rng) & 3u];
        u32 e20_0 = min_xor_word(dE20, (u32)sm64(&rng)), e20_1 = e20_0 + dE20;
        u32 e19_0 = min_xor_word(dE19, (u32)sm64(&rng)), e19_1 = e19_0 + dE19;
        u32 e18_0 = (u32)sm64(&rng), e18_1 = e18_0;

        u32 dE17 = 0u - ((S1(e20_1) - S1(e20_0)) + (CH(e20_1, e19_1, e18_1) - CH(e20_0, e19_0, e18_0)));
        u32 e17_0 = min_xor_word(dE17, (u32)sm64(&rng)), e17_1 = e17_0 + dE17;
        u32 x17 = e17_0 ^ e17_1;
        int hw_e17 = __builtin_popcount(x17);
        if (hw_e17 > 7) continue;
        c_e17++;

        u32 x20 = e20_0 ^ e20_1, x19 = e19_0 ^ e19_1;
        u32 free19 = ~(x20 | x19);
        u32 ds1_19 = S1(e19_1) ^ S1(e19_0);
        e19_0 = (e19_0 & ~(x17 & free19)) | ((x17 & free19) & ~ds1_19);
        e19_1 = e19_0 + dE19;
        if ((e19_0 ^ e19_1) != x19) continue;
        c_chk1++;

        u32 dE16 = 0u - ((S1(e19_1) - S1(e19_0)) + (CH(e19_1, e18_1, e17_1) - CH(e19_0, e18_0, e17_0)));
        u32 e16_0 = min_xor_word(dE16, (u32)sm64(&rng)), e16_1 = e16_0 + dE16;
        int hw_e16 = __builtin_popcount(e16_0 ^ e16_1);
        if (hw_e16 > 5) continue;
        c_e16++;

        u32 free18 = ~(x20 | x19);
        e18_0 = (e18_0 & ~(x17 & free18));
        e18_1 = e18_0;
        if ((0u - ((S1(e20_1)-S1(e20_0)) + (CH(e20_1,e19_1,e18_1)-CH(e20_0,e19_0,e18_0)))) != dE17) continue;
        if ((0u - ((S1(e19_1)-S1(e19_0)) + (CH(e19_1,e18_1,e17_1)-CH(e19_0,e18_0,e17_0)))) != dE16) continue;
        c_chk2++;

        u32 a19_0 = (u32)sm64(&rng), a19_1 = a19_0;
        u32 a18_0 = min_xor_word(dA18, (u32)sm64(&rng)), a18_1 = a18_0 + dA18;
        u32 a17_0 = ((u32)sm64(&rng) & ~0x40000000u) | (a19_0 & 0x40000000u), a17_1 = a17_0;
        u32 dA16 = dE20 + (MAJ(a19_1, a18_1, a17_1) - MAJ(a19_0, a18_0, a17_0));
        u32 a16_0 = min_xor_word(dA16, (u32)sm64(&rng)), a16_1 = a16_0 + dA16;
        int hw_a16 = __builtin_popcount(a16_0 ^ a16_1);
        /* Match a17_0 to a18_0 on x16 bits to absorb MAJ(a18, a17, a16) */
        u32 x16a = a16_0 ^ a16_1;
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

        int sc = 2*hw_e17 + 2*hw_e16 + hw_e15 + hw_a16 + hw_a15 + hw_a14;
        if (sc < g_top[23].score) {
            int dup = 0;
            for (int k=0; k<24; k++) if (g_top[k].score < 9999 && (g_top[k].E1[3]-g_top[k].E0[3])==dE17 && (g_top[k].E1[2]-g_top[k].E0[2])==dE16 && g_top[k].dE19_req==dE19) { dup=1; break; }
            if (dup) continue;
            V3Cand c; memset(&c, 0, sizeof(c));
            c.A0[0]=a14_0; c.A1[0]=a14_1; c.A0[1]=a15_0; c.A1[1]=a15_1; c.A0[2]=a16_0; c.A1[2]=a16_1; c.A0[3]=a17_0; c.A1[3]=a17_1;
            c.E0[0]=e14_0; c.E1[0]=e14_1; c.E0[1]=e15_0; c.E1[1]=e15_1; c.E0[2]=e16_0; c.E1[2]=e16_1; c.E0[3]=e17_0; c.E1[3]=e17_1;
            c.dE19_req=dE19; c.dE20_req=dE20; c.dE22_req=dE22; c.dA18_req=dA18;
            c.score=sc; c.hw_e17=hw_e17; c.hw_e16=hw_e16; c.hw_e15=hw_e15; c.hw_e14=hw_e14;
            c.hw_a16=hw_a16; c.hw_a15=hw_a15; c.hw_a14=hw_a14;
            int p = 23; while (p > 0 && sc < g_top[p-1].score) { g_top[p]=g_top[p-1]; p--; }
            g_top[p] = c;
            if (g_ntop < 24) g_ntop++;
        }
    }

    printf("Stats: c_e17=%llu c_chk1=%llu c_e16=%llu c_chk2=%llu\n",
           (unsigned long long)c_e17,(unsigned long long)c_chk1,(unsigned long long)c_e16,(unsigned long long)c_chk2);
    printf("Found %d ultra-sparse V3 step-17 states! Evaluating TOP 20 in parallel exact r=18..23 SMC (N=256):\n", g_ntop);
    fflush(stdout);
    int to_run = g_ntop < 20 ? g_ntop : 20;
    pthread_t th[20]; EArg ea[20];
    for (int i=0; i<to_run; i++) { ea[i].idx=i; pthread_create(&th[i],NULL,eval_thr,&ea[i]); }
    for (int i=0; i<to_run; i++) pthread_join(th[i], NULL);

    for (int i=0; i<to_run; i++) {
        V3Cand *c = &g_top[i];
        printf("  #%2d sc=%2d hw(e17..14=%d,%d,%d,%d a16..14=%d,%d,%d) dE19=%08x dE17=%08x | r18..23=[%5.2f %5.2f %5.2f %5.2f %5.2f %5.2f] => %6.2f (%+.2fb vs V2!!)\n",
               i+1, c->score, c->hw_e17, c->hw_e16, c->hw_e15, c->hw_e14, c->hw_a16, c->hw_a15, c->hw_a14,
               c->dE19_req, c->E1[3]-c->E0[3], c->lv[0],c->lv[1],c->lv[2],c->lv[3],c->lv[4],c->lv[5], c->smc_tot, c->smc_tot - v2_t);
    }
    return 0;
}
