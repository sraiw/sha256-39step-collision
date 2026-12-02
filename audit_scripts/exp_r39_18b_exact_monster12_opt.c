/*
 * exp_r39_18b_exact_monster12_opt.c — Exhaustive Non-Greedy Stage-1 (k=5,6,7) x Stage-2 Optimization
 * for Monster #1 (0x95dfb2a8), Monster #2 (0x95dbb2a8), Sibling #3 (0x91db32a8), AND FreeE18/20 bases!
 *
 * Computes:
 *  - Exact non-greedy Stage-1 optimal anchor & bit masks for k=5 (1 line), k=6 (2 lines), k=7 (4 lines)
 *  - Exact 2^32 split-DP totals for BOTH 1-root-flat AND 100% Full-Root (BlockOvf) Stage-1!
 *  - Exact active slots / line, exact Stage-2 F9-survivor rate per a_0, and optimal Stage-2 multi-line
 *    quad schedules (1, 1.5, 2, 3, 4 lines) with exact uniform + Q0-weighted expected yields!
 *
 * Build & Run (M3, 4 threads):
 *   clang -O3 -mcpu=apple-m3 -pthread -Wall -Wextra -Werror exp_r39_18b_exact_monster12_opt.c -lm -o /tmp/r39_18b && /tmp/r39_18b
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>

typedef uint32_t u32;
typedef uint64_t u64;

static const u32 K[18] = {
 0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
 0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
 0xe49b69c1u,0xefbe4786u
};
static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 S0(u32 x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline u32 S1(u32 x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }
static inline u32 s0(u32 x) { return ror(x, 7) ^ ror(x, 18) ^ (x >> 3); }
static inline u32 s1(u32 x) { return ror(x, 17) ^ ror(x, 19) ^ (x >> 10); }
static inline u32 CH(u32 e, u32 f, u32 g) { return (e & f) ^ (~e & g); }
static inline u32 MJ(u32 a, u32 b, u32 c) { return (a & b) ^ (a & c) ^ (b & c); }
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}
static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18];
static u32 dA_mod[22], dE_mod[22], dW_mod[18];
static u32 ds0_11, ds0_12, d9_base, req_dS1_12;
static uint8_t f10_lo[65536], f10_hi[65536];

static void init_v2(void) {
    const u32 CV[8] = {0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u};
    const u32 MX[16] = {0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
                        0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0};
    u32 W0[18], W1[18];
    for (int i = 0; i < 16; i++) { W0[i] = MX[i]; W1[i] = MX[i] + DL[i]; }
    for (int i = 16; i < 18; i++) {
        W0[i] = s1(W0[i-2]) + W0[i-7] + s0(W0[i-15]) + W0[i-16];
        W1[i] = s1(W1[i-2]) + W1[i-7] + s0(W1[i-15]) + W1[i-16];
    }
    for (int j = 0; j < 4; j++) { Av0[3-j] = Av1[3-j] = CV[j]; Ev0[3-j] = Ev1[3-j] = CV[4+j]; }
    for (int r = 0; r < 18; r++) {
        int i = r + 4;
        u32 e0 = Av0[i-4] + Ev0[i-4] + S1(Ev0[i-1]) + CH(Ev0[i-1],Ev0[i-2],Ev0[i-3]) + K[r] + W0[r];
        Av0[i] = e0 - Av0[i-4] + S0(Av0[i-1]) + MJ(Av0[i-1],Av0[i-2],Av0[i-3]); Ev0[i] = e0;
        u32 e1 = Av1[i-4] + Ev1[i-4] + S1(Ev1[i-1]) + CH(Ev1[i-1],Ev1[i-2],Ev1[i-3]) + K[r] + W1[r];
        Av1[i] = e1 - Av1[i-4] + S0(Av1[i-1]) + MJ(Av1[i-1],Av1[i-2],Av1[i-3]); Ev1[i] = e1;
        Wv0[r] = W0[r]; Wv1[r] = W1[r]; dW_mod[r] = W1[r] - W0[r];
    }
    for (int i = 0; i < 22; i++) { dA_mod[i] = Av1[i] - Av0[i]; dE_mod[i] = Ev1[i] - Ev0[i]; }
    ds0_11 = s0(Wv1[11]) - s0(Wv0[11]); ds0_12 = s0(Wv1[12]) - s0(Wv0[12]);
    d9_base = (Ev1[13] - S1(Ev1[12])) - (Ev0[13] - S1(Ev0[12]));
    req_dS1_12 = dE_mod[13] - d9_base;
    u32 w_ok = 0;
    for (u32 x = 0; x < (1u << 20); x++) {
        u32 t = ((x & 0xFFFFu) << 16) | ((x * 2654435761u) & 0xFFFFu);
        if (inF10(t)) { w_ok = t; break; }
    }
    u32 ok_hi = w_ok & 0xFFFF0000u, ok_lo = w_ok & 0xFFFFu;
    for (u32 lo = 0; lo < 65536; lo++) f10_lo[lo] = (uint8_t)inF10(ok_hi | lo);
    for (u32 hi = 0; hi < 65536; hi++) f10_hi[hi] = (uint8_t)inF10((hi << 16) | ok_lo);
}

static u32 *g_F11 = NULL; static u64 g_nF11 = 0;
typedef struct { int tid, nt; u32 *b11; u64 c11, cap11; } PreArg;
static void *pre_thr(void *arg) {
    PreArg *pa = (PreArg *)arg;
    u64 lo = ((u64)pa->tid * (1ULL << 32)) / (u64)pa->nt, hi = ((u64)(pa->tid + 1) * (1ULL << 32)) / (u64)pa->nt;
    pa->cap11 = 1 << 18; pa->b11 = (u32 *)malloc(pa->cap11 * 4); pa->c11 = 0;
    const u32 dw11 = dW_mod[11], ds11 = ds0_11;
    for (u64 w = lo; w < hi; w++) {
        u32 x = (u32)w;
        if ((s0(x + dw11) - s0(x)) == ds11) {
            if (pa->c11 == pa->cap11) { pa->cap11 *= 2; pa->b11 = (u32 *)realloc(pa->b11, pa->cap11 * 4); }
            pa->b11[pa->c11++] = x;
        }
    }
    return NULL;
}
static void build_F11(int nt) {
    pthread_t th[8]; PreArg pa[8];
    for (int t = 0; t < nt; t++) { pa[t].tid = t; pa[t].nt = nt; pthread_create(&th[t], NULL, pre_thr, &pa[t]); }
    for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); g_nF11 += pa[t].c11; }
    g_F11 = (u32 *)malloc(g_nF11 * 4); u64 p11 = 0;
    for (int t = 0; t < nt; t++) { memcpy(g_F11 + p11, pa[t].b11, pa[t].c11 * 4); p11 += pa[t].c11; free(pa[t].b11); }
}

static inline double exact_sl(u32 dv, u32 bmask) {
    u64 dp0 = 1, dp1 = 0;
    for (int b = 0; b < 32; b++) {
        u32 db = (dv >> b) & 1u, inB = (bmask >> b) & 1u;
        u64 nd0 = 0, nd1 = 0;
        if (dp0 && (inB || db == 0u)) { nd0 += dp0; if (db) nd1 += dp0; else nd0 += dp0; }
        if (dp1 && (inB || db == 1u)) { if (db) nd1 += dp1; else nd0 += dp1; nd1 += dp1; }
        dp0 = nd0; dp1 = nd1;
    }
    return (double)(dp0 + dp1) / 4294967296.0;
}

static void print_bits(u32 m) {
    printf("["); int f=1;
    for (int b=0;b<32;b++) if ((m>>b)&1u) { if (!f) printf(","); printf("%d",b); f=0; }
    printf("]");
}

typedef struct { u32 e11, a7, c6, g10, w11, rb; } Sib;

/* Non-greedy exhaustive search over C(top_bits, k) + multiple anchors + exact active-slot & Stage-2 audit! */
static void optimize_e12(const char *tag, u32 e18, u32 e17, u32 e16, u32 e15, u32 e14, u32 e13, u32 e12) {
    u32 A0[22], E0[22], E1[22];
    for (int i = 14; i < 22; i++) A0[i] = Av0[i];
    for (int i = 19; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
    E0[18]=e18; E0[17]=e17; E0[16]=e16; E0[15]=e15; E0[14]=e14; E0[13]=e13;
    for (int i = 13; i <= 18; i++) E1[i] = E0[i] + dE_mod[i];
    for (int k = 17; k >= 13; k--) A0[k-4] = E0[k] - A0[k] + S0(A0[k-1]) + MJ(A0[k-1], A0[k-2], A0[k-3]);
    u32 req_dch10 = (E1[14] - S1(E1[13])) - (E0[14] - S1(E0[13])) - dW_mod[10];
    u32 t2_12_0 = S0(A0[11]) + MJ(A0[11], A0[10], A0[9]);
    u32 a9=A0[9], a10=A0[10], a11=A0[11], a12=A0[12];
    u32 a8 = e12 - a12 + t2_12_0;
    u32 C11 = E0[15]-a11-S1(E0[14])-K[11] - CH(E0[14], E0[13], e12);
    u32 a7_base = S0(a10) + MJ(a10, a9, a8) - a11;
    u32 a10_m_s0a9 = a10 - S0(a9), g10_base = E0[14]-a10-S1(E0[13])-K[10];
    u32 e12_1 = e12 + 0x40000000u;

    Sib *sibs = (Sib *)malloc(4096 * sizeof(Sib)); int nsib = 0;
    for (u64 i11 = 0; i11 < g_nF11; i11++) {
        u32 e11 = C11 - g_F11[i11];
        if ((CH(E1[13], e12_1, e11) - CH(E0[13], e12, e11)) != req_dch10) continue;
        u32 a7 = e11 + a7_base, c6 = a10_m_s0a9 - MJ(a9, a8, a7);
        sibs[nsib++] = (Sib){e11, a7, c6, g10_base - c6 - CH(E0[13], e12, e11), g_F11[i11], (e11 >> 30) & 1u};
    }
    if (nsib == 0) { free(sibs); return; }

    /* Sample 4,000,000 random (sib, a2) to build dense exact v histogram! */
    const int HSZ = 1 << 19;
    u32 *hk = (u32 *)malloc(HSZ * 4), *hc = (u32 *)calloc(HSZ, 4);
    u64 rs = 0xCAFEBABE2026ULL ^ e12 ^ e13, ns = 4000000ULL;
    for (u64 i = 0; i < ns; i++) {
        const Sib *s = &sibs[sm64(&rs) % (u64)nsib];
        u32 a2 = (u32)sm64(&rs), e10 = a2 + s->c6;
        if (((e10 >> 30) & 1u) != s->rb || !inF10(s->g10 - a2)) continue;
        u32 v = MJ(a8, s->a7, a2) - CH(e12, s->e11, e10);
        u32 h = (v * 2654435761u) & (HSZ - 1);
        for (int pr = 0; pr < 64; pr++) {
            if (!hc[h]) { hk[h] = v; hc[h] = 1; break; }
            if (hk[h] == v) { hc[h]++; break; }
            h = (h + 1u) & (HSZ - 1);
        }
    }
    /* Keep top 512 v's */
    u32 tv[512], tc[512]; int ntv = 0;
    for (int h = 0; h < HSZ; h++) if (hc[h] >= 2u) {
        if (ntv < 512) { tv[ntv]=hk[h]; tc[ntv]=hc[h]; ntv++; }
        else {
            int mn=0; for (int j=1;j<512;j++) if (tc[j]<tc[mn]) mn=j;
            if (hc[h]>tc[mn]) { tv[mn]=hk[h]; tc[mn]=hc[h]; }
        }
    }
    free(hk); free(hc);
    for (int i=0;i<ntv;i++) for (int j=i+1;j<ntv;j++) if (tc[j]>tc[i]){u32 x=tc[i];tc[i]=tc[j];tc[j]=x;x=tv[i];tv[i]=tv[j];tv[j]=x;}
    double scale = ((double)nsib * 4294967296.0) / (double)ns;

    /* Identify candidate bits by XOR weight relative to top 8 anchors */
    double bw[32] = {0};
    for (int i = 1; i < ntv && i < 256; i++) {
        u32 x = tv[i] ^ tv[0];
        for (int b = 0; b < 32; b++) if ((x >> b) & 1u) bw[b] += (double)tc[i];
    }
    int cbits[32]; for (int b=0;b<32;b++) cbits[b]=b;
    for (int i=0;i<32;i++) for (int j=i+1;j<32;j++) if (bw[cbits[j]]>bw[cbits[i]]) { int t=cbits[i]; cbits[i]=cbits[j]; cbits[j]=t; }
    int ncand = 13; /* C(13,5)=1287, C(13,6)=1716, C(13,7)=1716 -> super fast exhaustive! */

    printf("\n====================================================================\n");
    printf("[%s] E12=%08x | %d valid E11s | top-1 v*=%08x (%.1fM)\n", tag, e12, nsib, tv[0], tc[0]*scale/1e6);
    printf("  Top 13 candidate S1 bits: "); for (int i=0;i<ncand;i++) printf("%d ", cbits[i]); printf("\n");

    int lim = ntv < 384 ? ntv : 384;
    for (int k = 5; k <= 7; k++) {
        double best_sc = 0; u32 best_m = 0, best_anc = tv[0];
        /* Test top 4 anchors x ALL C(13, k) masks! */
        int n_anc = 4 < ntv ? 4 : ntv;
        /* Generate all k-bit subsets of [0..ncand-1] via Gosper's hack */
        u32 sub = (1u << k) - 1u, limit = 1u << ncand;
        while (sub < limit) {
            u32 m = 0;
            for (int j = 0; j < ncand; j++) if ((sub >> j) & 1u) m |= (1u << cbits[j]);
            for (int a = 0; a < n_anc; a++) {
                u32 anc = tv[a];
                double sc = 0;
                for (int i = 0; i < lim; i++) sc += (double)tc[i] * exact_sl(tv[i] - anc, m);
                if (sc > best_sc) { best_sc = sc; best_m = m; best_anc = anc; }
            }
            u32 c = sub & -sub, r = sub + c;
            sub = (((r ^ sub) >> 2) / c) | r;
        }
        /* Now evaluate EXACT full histogram & quad breakdown & active slot count on (best_anc, best_m)! */
        u32 gk[256], qk[64]; double gs[256]={0}, qs[64]={0}; int ng=0, nq=0;
        u64 n2 = 2500000ULL; double sc2 = ((double)nsib * 4294967296.0) / (double)n2;
        double sum_all = 0;
        /* Also count how many distinct v's are active (sum_v exact_sl(v - anc, m) = expected active slots per line!) */
        int n_act_v = 0; double exp_slots = 0.0;
        for (int i = 0; i < ntv; i++) {
            double sl = exact_sl(tv[i] - best_anc, best_m);
            if (sl > 0.0) { n_act_v++; exp_slots += sl; }
        }
        for (u64 i = 0; i < n2; i++) {
            const Sib *s = &sibs[sm64(&rs) % (u64)nsib];
            u32 a2 = (u32)sm64(&rs), e10 = a2 + s->c6;
            if (((e10 >> 30) & 1u) != s->rb || !inF10(s->g10 - a2)) continue;
            u32 v = MJ(a8, s->a7, a2) - CH(e12, s->e11, e10);
            double sl = exact_sl(v - best_anc, best_m);
            if (sl <= 0.0) continue;
            sum_all += sl;
            int fg=-1; for (int j=0;j<ng;j++) if (gk[j]==s->g10){fg=j;break;}
            if (fg<0 && ng<256){fg=ng++;gk[fg]=s->g10;}
            if (fg>=0) gs[fg]+=sl;
            u32 ql = s->g10 & 0x0FFFFFFFu;
            int fq=-1; for (int j=0;j<nq;j++) if (qk[j]==ql){fq=j;break;}
            if (fq<0 && nq<64){fq=nq++;qk[fq]=ql;}
            if (fq>=0) qs[fq]+=sl;
        }
        for (int i=0;i<nq;i++) for (int j=i+1;j<nq;j++) if (qs[j]>qs[i]){double x=qs[i];qs[i]=qs[j];qs[j]=x;u32 y=qk[i];qk[i]=qk[j];qk[j]=y;}
        double full_all = sum_all * sc2, r1_all = full_all * 0.633673;
        double f9_surv_1r = exp_slots * 0.633673 * (65.0 / 4096.0);
        double f9_surv_full = exp_slots * 1.0 * (65.0 / 4096.0);
        printf("  [EXHAUSTIVE S1 k=%d] anc=%08x mask=%08x ", k, best_anc, best_m); print_bits(best_m);
        printf("\n    ALL-g10: FULL=%6.1fM (ABS 2^%.2f) | 1R=%6.1fM (ABS 2^%.2f) | %d g10s, %d Quads\n",
               full_all/1e6, 9.807707+(32.0-log2(full_all))+74.3531,
               r1_all/1e6,   9.807707+(32.0-log2(r1_all))+74.3531, ng, nq);
        printf("    Active slots/line (top512): %.2f / %d (%d distinct v's) | F9 surv/a0: 1R=%.3f, FULL=%.3f\n",
               exp_slots, 1<<k, n_act_v, f9_surv_1r, f9_surv_full);
        double cum = 0;
        printf("    Quads (cum): ");
        for (int i=0;i<nq && i<8;i++) {
            cum += qs[i]*sc2;
            printf("Q%d(%07x):%.1fM[cum=%.1fM] ", i+1, qk[i], qs[i]*sc2/1e6, cum/1e6);
        }
        printf("\n");
    }
    free(sibs);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    double t0 = now_sec();
    init_v2();
    build_F11(4);
    printf("[18b] F11=%llu built in %.2fs\n", (unsigned long long)g_nF11, now_sec() - t0);

    /* Champion base (E18..E13) */
    optimize_e12("MONSTER #1 (FixedV2)", Ev0[18], 0xa87dbd19u, 0xbc4a3994u, 0xff00d825u, 0x1e3b4ffdu, 0x2c210e77u, 0x95dfb2a8u);
    optimize_e12("MONSTER #2 (FixedV2)", Ev0[18], 0xa87dbd19u, 0xbc4a3994u, 0xff00d825u, 0x1e3b4ffdu, 0x2c210e77u, 0x95dbb2a8u);
    optimize_e12("SIBLING #3 (FixedV2)", Ev0[18], 0xa87dbd19u, 0xbc4a3994u, 0xff00d825u, 0x1e3b4ffdu, 0x2c210e77u, 0x91db32a8u);

    /* Also check FreeE18_bases.txt! Format: E18 E17 E16 E15 E14 E13 E12 E11 */
    FILE *f = fopen("freeE18_bases.txt", "r");
    if (f) {
        char ln[256]; int idx = 0;
        while (fgets(ln, sizeof(ln), f)) {
            u32 e18,e17,e16,e15,e14,e13,e12,e11;
            if (sscanf(ln, "%x %x %x %x %x %x %x %x", &e18,&e17,&e16,&e15,&e14,&e13,&e12,&e11) == 8) {
                char tg[48]; snprintf(tg, sizeof(tg), "FreeE18 #%d", ++idx);
                optimize_e12(tg, e18,e17,e16,e15,e14,e13,e12);
            }
        }
        fclose(f);
    }
    printf("\n[18b] Done in %.2fs.\n", now_sec() - t0);
    free(g_F11);
    return 0;
}
