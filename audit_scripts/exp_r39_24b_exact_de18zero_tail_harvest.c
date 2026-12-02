/*
 * exp_r39_24b_exact_de18zero_tail_harvest.c — Exact Bit-DP + GF(2) dE[18]==0 (hw14==0!) Tail Harvester
 * for BOTH V3 (b=30, hw17 <= 7) AND b=31 MSB (hw17 <= 8, BOTH Route B1 & Route B2 parities)!
 *
 * Breakthrough over exp_r39_19l:
 *   Instead of picking random free bits of e17_0 and hoping dS1(e17) cancels dA14,
 *   we solve:
 *       dS1(e17) + dCH(e17, e16, e15) == -dA14   (EXACT dE14 == dE[18] == 0!!)
 *   algebraically in ~1 us via exact 32-bit carry-DP + GF(2) linear solve on the 24..26 free
 *   bits of e17_0 (while simultaneously choosing free (e16_b, e15_b) on active bits of xE17)!
 *   Also evaluates all top dE[18]==0 winners in exact modular r=18..23 SMC (N=512) and tags
 *   every b=31 tail with its Mod-2 Parity bit: p_rhs = (dS1(E20) + dCH(E20,E19,E18))_0!
 *     - p_rhs == 0 => Route B1 (needs A16 parity 1!)
 *     - p_rhs == 1 => Route B2 (matches exact R1_A16 = 0x09800000 with parity 0!!)
 *
 * Build & Run:
 *   clang -O3 -march=native -pthread -Wall -Wextra -Werror \
 *         audit_scripts/exp_r39_24b_exact_de18zero_tail_harvest.c -lm -o /tmp/r39_24b && /tmp/r39_24b
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

typedef uint32_t u32;
typedef uint64_t u64;

static const u32 K[39] = {
 0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
 0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
 0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
 0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
 0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu
};
static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 S0(u32 x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline u32 S1(u32 x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }
static inline u32 CH(u32 x, u32 y, u32 z) { return (x & y) ^ (~x & z); }
static inline u32 MAJ(u32 x, u32 y, u32 z) { return (x & y) ^ (x & z) ^ (y & z); }

static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline u32 min_xor_mask(u32 d) {
    u32 best_x = d; int best_hw = 33;
    for (int neg = 0; neg < 2; neg++) {
        u64 v = neg ? (u64)(0u - d) : (u64)d;
        u32 fv = 0;
        for (int b = 0; b < 32; b++) {
            if (v & 1ULL) {
                if (v & 2ULL) { if (!neg) fv |= (1u << b); v += 1ULL; }
                else          { if (neg)  fv |= (1u << b); v -= 1ULL; }
            }
            v >>= 1;
        }
        u32 x = fv ^ (fv + d);
        int hw = __builtin_popcount(x);
        if (hw < best_hw) { best_hw = hw; best_x = x; }
    }
    return best_x;
}

static inline u32 min_xor_word(u32 d, u32 rnd) {
    u32 x = min_xor_mask(d);
    u32 wm = x & 0x7fffffffu, wv = ((x - d) >> 1) & 0x7fffffffu;
    return (rnd & ~wm) | wv;
}

static u32 S1_ROW[32];

static int solve_gf2(u32 e_mask, u32 e_val, u32 s1_mask, u32 s1_val, u32 rnd, u32 *out_x) {
    u32 piv_m[32] = {0}; int piv_r[32] = {0}, is_piv[32] = {0};
    for (int b = 0; b < 32; b++) if ((e_mask >> b) & 1u) {
        u32 m = 1u << b; int r = (e_val >> b) & 1;
        for (int k = 31; k >= 0; k--) if (((m >> k) & 1u) && is_piv[k]) { m ^= piv_m[k]; r ^= piv_r[k]; }
        if (m == 0) { if (r) return 0; }
        else { int hb = 31 - __builtin_clz(m); is_piv[hb] = 1; piv_m[hb] = m; piv_r[hb] = r; }
    }
    for (int b = 0; b < 32; b++) if ((s1_mask >> b) & 1u) {
        u32 m = S1_ROW[b]; int r = (s1_val >> b) & 1;
        for (int k = 31; k >= 0; k--) if (((m >> k) & 1u) && is_piv[k]) { m ^= piv_m[k]; r ^= piv_r[k]; }
        if (m == 0) { if (r) return 0; }
        else { int hb = 31 - __builtin_clz(m); is_piv[hb] = 1; piv_m[hb] = m; piv_r[hb] = r; }
    }
    u32 x = 0;
    for (int b = 0; b < 32; b++) {
        if (!is_piv[b]) { if ((rnd >> b) & 1u) x |= (1u << b); }
        else {
            int val = piv_r[b] ^ (__builtin_parity(piv_m[b] & x));
            if (val) x |= (1u << b);
        }
    }
    *out_x = x;
    return 1;
}

typedef struct { int8_t s1_req, e_req, ch_opt, next_c; } Opt18;

/*
 * Solve dS1(e17) + dCH(e17, e16, e15) == target (mod 2^32) for e17_0 (with e17_0^(e17_0+dE17)==x17)
 * AND free bits of (e16_0, e15_0) on bits where x17=1 and x16=x15=0!
 * Wait: changing e16_0/e15_0 on free bits outside (x16|x15) MUST NOT break r=19/20!
 *   - r=20 uses CH(e19, e18, e17): does NOT depend on e16 or e15!
 *   - r=19 uses CH(e18, e17, e16): since e18_0==e18_1, bit b of e16 only affects CH(e18,e17,e16) if e18_b==0!
 *     Wait: we ALREADY know e18_0; if (e18_0>>b)&1 == 1, changing e16_b has ZERO effect on r=19!
 *     And e15 does NOT appear in r=19 or r=20 AT ALL!
 *     So on EVERY bit b where (x17>>b)&1 && !((x15>>b)&1):
 *       e15_b is 100% FREE!! It can be chosen 0 or 1 WITHOUT affecting r=19, r=20, or r=21!
 */
static int solve_r18_de14_zero(u32 dE17, u32 x17, u32 e16_0, u32 e16_1, u32 x16,
                               u32 e15_0, u32 e15_1, u32 x15,
                               u32 pin_e17_m, u32 pin_e17_v, u32 target, u32 rnd,
                               u32 *out_e17_0, u32 *out_e16_0, u32 *out_e15_0) {
    u32 rhs = x17 - dE17;
    if (rhs & 1u) return 0;
    u32 wm17 = x17 & 0x7fffffffu;
    u32 wv17 = (rhs >> 1) & 0x7fffffffu;
    if (wv17 & ~wm17) return 0;
    /* Merge pin_e17_m (bits where x19=1 & x17=0) */
    if ((wm17 & pin_e17_m) && (((wv17 ^ pin_e17_v) & wm17 & pin_e17_m) != 0)) return 0;
    wm17 |= pin_e17_m;
    wv17 |= (pin_e17_v & pin_e17_m);
    u32 ms1 = S1(x17);

    /* ch_opt encodes (fv<<1)|gv if >=0, else -1 (unchanged) */
    Opt18 opts[32][3][16];
    int nopt[32][3];
    memset(nopt, 0, sizeof(nopt));

    for (int b = 0; b < 32; b++) {
        int tb = (target >> b) & 1;
        int x17b = (x17 >> b) & 1, ms1b = (ms1 >> b) & 1;
        int f0 = (e16_0 >> b) & 1, f1 = (e16_1 >> b) & 1;
        int g0 = (e15_0 >> b) & 1, g1 = (e15_1 >> b) & 1;
        int f_free = !((x16 >> b) & 1);
        int g_free = !((x15 >> b) & 1);

        int nch = 0; int8_t ch_e[6], ch_fg[6]; int ch_d[6];
        if (x17b) {
            int e_lo = (b < 31) ? ((wv17 >> b) & 1) : 0;
            int e_hi = (b < 31) ? e_lo : 1;
            for (int e0 = e_lo; e0 <= e_hi; e0++) {
                int e1 = e0 ^ 1;
                int fv_lo = f_free ? 0 : f0, fv_hi = f_free ? 1 : f0;
                int gv_lo = g_free ? 0 : g0, gv_hi = g_free ? 1 : g0;
                for (int fv = fv_lo; fv <= fv_hi; fv++) {
                    int tf0 = f_free ? fv : f0, tf1 = f_free ? fv : f1;
                    for (int gv = gv_lo; gv <= gv_hi; gv++) {
                        int tg0 = g_free ? gv : g0, tg1 = g_free ? gv : g1;
                        int d = (e1 ? tf1 : tg1) - (e0 ? tf0 : tg0);
                        int dup = 0;
                        for (int k = 0; k < nch; k++) if (ch_e[k] == e0 && ch_d[k] == d) { dup = 1; break; }
                        if (!dup && nch < 6) {
                            ch_e[nch] = (int8_t)e0;
                            ch_fg[nch] = (int8_t)((f_free ? ((fv << 2) | 8) : 0) | (g_free ? ((gv << 0) | 2) : 0));
                            ch_d[nch] = d; nch++;
                        }
                    }
                }
            }
        } else {
            int d0 = g1 - g0, d1 = f1 - f0;
            if (d0 == d1) { ch_e[0] = -1; ch_fg[0] = 0; ch_d[0] = d0; nch = 1; }
            else {
                ch_e[0] = 0; ch_fg[0] = 0; ch_d[0] = d0;
                ch_e[1] = 1; ch_fg[1] = 0; ch_d[1] = d1;
                nch = 2;
            }
        }

        int ns1 = 0; int8_t s1_r[2]; int s1_d[2];
        if (!ms1b) { s1_r[0] = -1; s1_d[0] = 0; ns1 = 1; }
        else if (b == 31) { s1_r[0] = -1; s1_d[0] = 1; ns1 = 1; }
        else { s1_r[0] = 0; s1_d[0] = 1; s1_r[1] = 1; s1_d[1] = -1; ns1 = 2; }

        for (int ci = 0; ci < 3; ci++) {
            int cin = ci - 1;
            for (int i = 0; i < nch; i++) for (int j = 0; j < ns1; j++) {
                int sum = s1_d[j] + ch_d[i] + cin;
                if ((sum & 1) != tb) continue;
                int cout = (b == 31) ? 0 : ((sum - tb) >> 1);
                if (cout < -1 || cout > 1) continue;
                if (nopt[b][ci] < 16)
                    opts[b][ci][nopt[b][ci]++] = (Opt18){ s1_r[j], ch_e[i], ch_fg[i], (int8_t)(cout + 1) };
            }
        }
    }

    uint8_t reach[33][3];
    memset(reach, 0, sizeof(reach));
    reach[32][0] = reach[32][1] = reach[32][2] = 1;
    for (int b = 31; b >= 0; b--) for (int ci = 0; ci < 3; ci++)
        for (int k = 0; k < nopt[b][ci]; k++)
            if (reach[b+1][opts[b][ci][k].next_c]) { reach[b][ci] = 1; break; }
    if (!reach[0][1]) return 0;

    int nodes = 0;
    struct { int b, ci, k; u32 em, ev, sm, sv, fm, fv, gm, gv; } stk[33];
    int sp = 0;
    stk[0].b = 0; stk[0].ci = 1; stk[0].k = 0;
    stk[0].em = wm17; stk[0].ev = wv17; stk[0].sm = 0; stk[0].sv = 0;
    stk[0].fm = 0; stk[0].fv = 0; stk[0].gm = 0; stk[0].gv = 0;
    while (sp >= 0 && nodes < 128) {
        int b = stk[sp].b;
        if (b == 32) {
            nodes++;
            u32 e17_0 = 0;
            if (solve_gf2(stk[sp].em, stk[sp].ev, stk[sp].sm, stk[sp].sv, rnd, &e17_0)) {
                u32 e17_1 = e17_0 + dE17;
                u32 ne16_0 = (e16_0 & ~stk[sp].fm) | stk[sp].fv;
                u32 ne16_1 = ne16_0 + (e16_1 - e16_0);
                u32 ne15_0 = (e15_0 & ~stk[sp].gm) | stk[sp].gv;
                u32 ne15_1 = ne15_0 + (e15_1 - e15_0);
                if ((e17_0 ^ e17_1) == x17 && (ne16_0 ^ ne16_1) == x16 && (ne15_0 ^ ne15_1) == x15 &&
                    ((S1(e17_1) - S1(e17_0)) + (CH(e17_1, ne16_1, ne15_1) - CH(e17_0, ne16_0, ne15_0))) == target) {
                    *out_e17_0 = e17_0;
                    *out_e16_0 = ne16_0;
                    *out_e15_0 = ne15_0;
                    return 1;
                }
            }
            sp--; continue;
        }
        int ci = stk[sp].ci;
        if (stk[sp].k >= nopt[b][ci]) { sp--; continue; }
        Opt18 o = opts[b][ci][stk[sp].k++];
        if (!reach[b+1][o.next_c]) continue;
        u32 em = stk[sp].em, ev = stk[sp].ev, sm = stk[sp].sm, sv = stk[sp].sv;
        u32 fm = stk[sp].fm, fv = stk[sp].fv, gm = stk[sp].gm, gv = stk[sp].gv;
        if (o.e_req >= 0) {
            if ((em >> b) & 1u) { if (((ev >> b) & 1u) != (u32)o.e_req) continue; }
            else { em |= (1u << b); if (o.e_req) ev |= (1u << b); }
        }
        if (o.s1_req >= 0) { sm |= (1u << b); if (o.s1_req) sv |= (1u << b); }
        if (o.ch_opt & 8) { fm |= (1u << b); if (o.ch_opt & 4) fv |= (1u << b); }
        if (o.ch_opt & 2) { gm |= (1u << b); if (o.ch_opt & 1) gv |= (1u << b); }
        sp++;
        stk[sp].b = b + 1; stk[sp].ci = o.next_c; stk[sp].k = 0;
        stk[sp].em = em; stk[sp].ev = ev; stk[sp].sm = sm; stk[sp].sv = sv;
        stk[sp].fm = fm; stk[sp].fv = fv; stk[sp].gm = gm; stk[sp].gv = gv;
    }
    return 0;
}

typedef struct {
    int is_b31, p_rhs, hw17, hw16, hw15, hwA14, hwA15, hwA16, score;
    u32 A0[4], A1[4], E0[4], E1[4], dE19;
    double smc;
} TailCand;

typedef struct { u32 A[2][10], E[2][10]; } MiniSt;
static double eval_smc(const TailCand *vc, int N, u64 seed) {
    u64 rs = seed;
    MiniSt *cur = (MiniSt *)malloc((size_t)N * sizeof(MiniSt));
    MiniSt *nx  = (MiniSt *)malloc((size_t)N * sizeof(MiniSt));
    for (int i=0; i<N; i++) for (int j=0; j<4; j++) {
        cur[i].A[0][j]=vc->A0[j]; cur[i].A[1][j]=vc->A1[j];
        cur[i].E[0][j]=vc->E0[j]; cur[i].E[1][j]=vc->E1[j];
    }
    u32 *p_CE0=(u32*)malloc((size_t)N*4), *p_CE1=(u32*)malloc((size_t)N*4);
    u32 *p_CA0=(u32*)malloc((size_t)N*4), *p_CA1=(u32*)malloc((size_t)N*4);
    u32 dA18 = vc->is_b31 ? 0x80000000u : 0xc0000000u;
    u32 dE20 = vc->is_b31 ? 0xf9fe0000u : 0xfcff0000u;
    u32 dE22 = vc->is_b31 ? 0x80000000u : 0xc0000000u;
    double tot = 0.0;
    for (int r=18; r<=23; r++) {
        int ic=r-14;
        for (int i=0; i<N; i++) {
            MiniSt *p=&cur[i];
            u32 T1_0=p->E[0][ic-4]+S1(p->E[0][ic-1])+CH(p->E[0][ic-1],p->E[0][ic-2],p->E[0][ic-3])+K[r];
            u32 T1_1=p->E[1][ic-4]+S1(p->E[1][ic-1])+CH(p->E[1][ic-1],p->E[1][ic-2],p->E[1][ic-3])+K[r];
            u32 T2_0=S0(p->A[0][ic-1])+MAJ(p->A[0][ic-1],p->A[0][ic-2],p->A[0][ic-3]);
            u32 T2_1=S0(p->A[1][ic-1])+MAJ(p->A[1][ic-1],p->A[1][ic-2],p->A[1][ic-3]);
            p_CE0[i]=p->A[0][ic-4]+T1_0; p_CE1[i]=p->A[1][ic-4]+T1_1;
            p_CA0[i]=T1_0+T2_0;          p_CA1[i]=T1_1+T2_1;
        }
        int got=0; u64 tries=0;
        while (got < N) {
            tries++; if (tries > 60000000ULL) { tot=-999.0; goto done; }
            int idx=(int)(sm64(&rs)%(u64)N); u32 wx=(u32)(sm64(&rs)>>32);
            u32 ex=p_CE0[idx]+wx, ey=p_CE1[idx]+wx, ax=p_CA0[idx]+wx, ay=p_CA1[idx]+wx;
            if (r==18 && ((ay-ax)!=dA18 || ex!=ey)) continue;
            if (r==19 && (ax!=ay || (ey-ex)!=vc->dE19)) continue;
            if (r==20 && (ax!=ay || (ey-ex)!=dE20)) continue;
            if (r==21 && (ax!=ay || ex!=ey)) continue;
            if (r==22 && (ax!=ay || (ey-ex)!=dE22)) continue;
            if (r==23) {
                if (ax!=ay || ex!=ey) continue;
                if (!vc->is_b31 && ((ex>>30)&1u)!=0u) continue;
            }
            if (r<23) {
                MiniSt *p=&cur[idx]; int ni=ic+1;
                u32 t1_0=p->E[0][ni-4]+S1(ex)+CH(ex,p->E[0][ni-2],p->E[0][ni-3]);
                u32 t1_1=p->E[1][ni-4]+S1(ey)+CH(ey,p->E[1][ni-2],p->E[1][ni-3]);
                u32 t2_0=S0(ax)+MAJ(ax,p->A[0][ni-2],p->A[0][ni-3]);
                u32 t2_1=S0(ay)+MAJ(ay,p->A[1][ni-2],p->A[1][ni-3]);
                u32 de_nx=(p->A[1][ni-4]+t1_1)-(p->A[0][ni-4]+t1_0), da_nx=(t1_1+t2_1)-(t1_0+t2_0);
                if (da_nx!=0u) continue;
                int nr=r+1;
                if (nr==19 && de_nx!=vc->dE19) continue;
                if (nr==20 && de_nx!=dE20) continue;
                if (nr==21 && de_nx!=0u) continue;
                if (nr==22 && de_nx!=dE22) continue;
                if (nr==23 && de_nx!=0u) continue;
            }
            MiniSt s=cur[idx]; s.E[0][ic]=ex; s.E[1][ic]=ey; s.A[0][ic]=ax; s.A[1][ic]=ay; nx[got++]=s;
        }
        tot += log2((double)(N-1)/(double)(tries-1));
        MiniSt *tmp=cur; cur=nx; nx=tmp;
    }
done:
    free(cur); free(nx); free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1);
    return tot;
}

#define TOPK 40
static TailCand g_v3_6[TOPK], g_v3_7[TOPK], g_b31_p0[TOPK], g_b31_p1[TOPK];
static int g_cnt_v3_6=0, g_cnt_v3_7=0, g_cnt_b31_p0=0, g_cnt_b31_p1=0;
static u64 g_hits_v3=0, g_hits_b31=0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void add_cand(TailCand *arr, int *cnt, const TailCand *c) {
    pthread_mutex_lock(&g_mtx);
    for (int i = 0; i < *cnt; i++) {
        if ((arr[i].E1[3]-arr[i].E0[3])==(c->E1[3]-c->E0[3]) &&
            (arr[i].E1[2]-arr[i].E0[2])==(c->E1[2]-c->E0[2]) &&
            (arr[i].A1[0]-arr[i].A0[0])==(c->A1[0]-c->A0[0]) && arr[i].dE19==c->dE19) {
            if (c->score < arr[i].score) arr[i] = *c;
            pthread_mutex_unlock(&g_mtx); return;
        }
    }
    if (*cnt < TOPK) arr[(*cnt)++] = *c;
    else {
        int wi = 0;
        for (int i = 1; i < *cnt; i++) if (arr[i].score > arr[wi].score) wi = i;
        if (c->score < arr[wi].score) arr[wi] = *c;
    }
    pthread_mutex_unlock(&g_mtx);
}

static void *search_thr(void *arg) {
    int tid = *(int *)arg;
    int is_b31 = (tid >= 4); /* 4 threads for V3 (b=30), 4 threads for b=31 MSB! */
    u64 rng = 0x2026120124b0ULL + (u64)tid * 0x9e3779b97f4a7c15ULL;
    const u32 dE19_v3[4]  = {0xfff80020u, 0x00080020u, 0xfff7ffe0u, 0x0007ffe0u};
    const u32 dE19_b31[4] = {0xfff00040u, 0x00100040u, 0xffefffc0u, 0x000fffc0u};
    u32 dE20 = is_b31 ? 0xf9fe0000u : 0xfcff0000u;
    u32 dA18 = is_b31 ? 0x80000000u : 0xc0000000u;
    u32 b_msb = is_b31 ? 0x80000000u : 0x40000000u;
    int max_hw17 = is_b31 ? 8 : 7;

    u64 loc_hits = 0;
    for (u64 it = 0; it < 2000000ULL; it++) {
        u32 dE19 = is_b31 ? dE19_b31[sm64(&rng) & 3u] : dE19_v3[sm64(&rng) & 3u];
        u32 e20_0 = min_xor_word(dE20, (u32)sm64(&rng)), e20_1 = e20_0 + dE20;
        u32 e19_0 = min_xor_word(dE19, (u32)sm64(&rng)), e19_1 = e19_0 + dE19;
        u32 e18_0 = (u32)sm64(&rng), e18_1 = e18_0;

        u32 dE17 = 0u - ((S1(e20_1)-S1(e20_0)) + (CH(e20_1,e19_1,e18_1)-CH(e20_0,e19_0,e18_0)));
        u32 x17 = min_xor_mask(dE17);
        int hw17 = __builtin_popcount(x17);
        if (hw17 > max_hw17) continue;

        /* Optimize free bits of e19_0 on x17 to minimize hw(dE16)! */
        u32 x20 = e20_0 ^ e20_1, x19 = e19_0 ^ e19_1;
        u32 free19 = ~(x20 | x19);
        u32 ds1_19 = S1(e19_1) ^ S1(e19_0);
        e19_0 = (e19_0 & ~(x17 & free19)) | ((x17 & free19) & ~ds1_19);
        e19_1 = e19_0 + dE19;
        if ((e19_0 ^ e19_1) != x19) continue;

        /* Set e18_0 = 0 on (x17 & ~(x20|x19)) so CH(e18, e17, e16) stays sparse! */
        u32 free18 = ~(x20 | x19);
        e18_0 &= ~(x17 & free18);
        e18_1 = e18_0;
        if ((0u - ((S1(e20_1)-S1(e20_0)) + (CH(e20_1,e19_1,e18_1)-CH(e20_0,e19_0,e18_0)))) != dE17) continue;

        u32 e17_tmp = min_xor_word(dE17, (u32)sm64(&rng)), e17_tmp1 = e17_tmp + dE17;
        u32 dE16 = 0u - ((S1(e19_1)-S1(e19_0)) + (CH(e19_1,e18_1,e17_tmp1)-CH(e19_0,e18_0,e17_tmp)));
        u32 e16_0 = min_xor_word(dE16, (u32)sm64(&rng)), e16_1 = e16_0 + dE16;
        u32 x16 = e16_0 ^ e16_1;
        int hw16 = __builtin_popcount(x16);
        if (hw16 > (is_b31 ? 4 : 3)) continue;

        u32 a19_0 = (u32)sm64(&rng), a19_1 = a19_0;
        u32 a18_0 = min_xor_word(dA18, (u32)sm64(&rng)), a18_1 = a18_0 + dA18;
        u32 a17_0 = ((u32)sm64(&rng) & ~b_msb) | (a19_0 & b_msb), a17_1 = a17_0;
        u32 dA16 = dE20 + (MAJ(a19_1,a18_1,a17_1) - MAJ(a19_0,a18_0,a17_0));
        u32 a16_0 = min_xor_word(dA16, (u32)sm64(&rng)), a16_1 = a16_0 + dA16;
        u32 x16a = a16_0 ^ a16_1;
        a17_0 = (a17_0 & ~(x16a & ~b_msb)) | (a18_0 & (x16a & ~b_msb)); a17_1 = a17_0;

        u32 dA15 = dE19 + (S0(a18_1)-S0(a18_0)) + (MAJ(a18_1,a17_1,a16_1)-MAJ(a18_0,a17_0,a16_0));
        u32 a15_0 = min_xor_word(dA15, (u32)sm64(&rng)), a15_1 = a15_0 + dA15;
        u32 dE15 = dE19 - dA15 - (CH(e18_1,e17_tmp1,e16_1) - CH(e18_0,e17_tmp,e16_0));
        u32 e15_0 = min_xor_word(dE15, (u32)sm64(&rng)), e15_1 = e15_0 + dE15;
        u32 x15 = e15_0 ^ e15_1;
        int hw15 = __builtin_popcount(x15);
        if (hw15 > (is_b31 ? 4 : 3)) continue;

        /* Pin e17 on (x19 & ~x17) so r=20 CH(e19, e18, e17) is 100% preserved! */
        u32 pin_e17_m = x19 & ~x17;
        u32 pin_e17_v = e17_tmp & pin_e17_m;

        /* Try 8 choices of a17_0 on (x15a & ~x16a & ~b_msb) -> varies dA14 freely! */
        u32 x15a = a15_0 ^ a15_1;
        u32 free_a17 = (x15a & ~x16a & ~b_msb);
        for (int tries_a = 0; tries_a < 8; tries_a++) {
            u32 ta17 = (tries_a == 0) ? a17_0 : ((a17_0 & ~free_a17) | ((u32)sm64(&rng) & free_a17));
            u32 dA14 = (0u - dA18) + (MAJ(ta17,a16_1,a15_1) - MAJ(ta17,a16_0,a15_0));
            u32 sol_e17 = 0, sol_e16 = 0, sol_e15 = 0;
            if (!solve_r18_de14_zero(dE17, x17, e16_0, e16_1, x16, e15_0, e15_1, x15,
                                     pin_e17_m, pin_e17_v, 0u - dA14, (u32)sm64(&rng),
                                     &sol_e17, &sol_e16, &sol_e15))
                continue;
            u32 sol_e17_1 = sol_e17 + dE17;
            u32 sol_e16_1 = sol_e16 + dE16;
            u32 sol_e15_1 = sol_e15 + dE15;
            u32 chk_dE16 = 0u - ((S1(e19_1)-S1(e19_0)) + (CH(e19_1,e18_1,sol_e17_1)-CH(e19_0,e18_0,sol_e17)));
            if (chk_dE16 != dE16) continue;
            u32 chk_dE15 = dE19 - dA15 - (CH(e18_1,sol_e17_1,sol_e16_1) - CH(e18_0,sol_e17,sol_e16));
            if (chk_dE15 != dE15) continue;
            u32 chk_dE14 = 0u - (dA14 + (S1(sol_e17_1)-S1(sol_e17)) + (CH(sol_e17_1,sol_e16_1,sol_e15_1)-CH(sol_e17,sol_e16,sol_e15)));
            if (chk_dE14 != 0u) continue;

            loc_hits++;
            u32 a14_0 = min_xor_word(dA14, (u32)sm64(&rng)), a14_1 = a14_0 + dA14;
            int p_s1 = __builtin_parity(x16 & ((1u<<6)|(1u<<11)|(1u<<25)));
            int p_ch = (int)((CH(sol_e16_1, sol_e15_1, 0u) ^ CH(sol_e16, sol_e15, 0u)) & 1u);
            int p_rhs = p_s1 ^ p_ch;

            TailCand c; memset(&c, 0, sizeof(c));
            c.is_b31 = is_b31; c.p_rhs = p_rhs;
            c.A0[0]=a14_0; c.A1[0]=a14_1; c.A0[1]=a15_0; c.A1[1]=a15_1; c.A0[2]=a16_0; c.A1[2]=a16_1; c.A0[3]=ta17; c.A1[3]=ta17;
            c.E0[0]=0u;    c.E1[0]=0u;    c.E0[1]=sol_e15; c.E1[1]=sol_e15_1; c.E0[2]=sol_e16; c.E1[2]=sol_e16_1; c.E0[3]=sol_e17; c.E1[3]=sol_e17_1;
            c.dE19=dE19; c.hw17=hw17; c.hw16=hw16; c.hw15=hw15;
            c.hwA14=__builtin_popcount(a14_0^a14_1); c.hwA15=__builtin_popcount(a15_0^a15_1); c.hwA16=__builtin_popcount(x16a);
            c.score = 10*hw17 + 4*hw16 + 3*hw15 + c.hwA14 + c.hwA15;
            if (!is_b31) {
                if (hw17 == 6) add_cand(g_v3_6, &g_cnt_v3_6, &c);
                else           add_cand(g_v3_7, &g_cnt_v3_7, &c);
            } else {
                if (p_rhs == 0) add_cand(g_b31_p0, &g_cnt_b31_p0, &c);
                else            add_cand(g_b31_p1, &g_cnt_b31_p1, &c);
            }
            break;
        }
    }
    pthread_mutex_lock(&g_mtx);
    if (!is_b31) g_hits_v3 += loc_hits; else g_hits_b31 += loc_hits;
    pthread_mutex_unlock(&g_mtx);
    return NULL;
}

static void sort_c(TailCand *a, int n) {
    for (int i=0; i<n; i++) for (int j=i+1; j<n; j++) if (a[j].score < a[i].score) { TailCand t=a[i]; a[i]=a[j]; a[j]=t; }
}

static void eval_and_save(const char *label, const char *path, TailCand *arr, int cnt, double v2_ref) {
    sort_c(arr, cnt);
    printf("\n=== %s (EXACT dE[18]==0!! unique=%d) ===\n", label, cnt);
    FILE *fp = fopen(path, "w");
    for (int i = 0; i < cnt && i < 20; i++) {
        arr[i].smc = eval_smc(&arr[i], 512, 9001ULL + (u64)i);
        TailCand *c = &arr[i];
        printf("  #%2d hw(e17..14=%d,%d,%d,0 a16..14=%d,%d,%d) p_rhs=%d dE17=%08x xE17=%08x | smc=%6.2f (%+.2fb vs V2!)\n",
               i+1, c->hw17, c->hw16, c->hw15, c->hwA16, c->hwA15, c->hwA14, c->p_rhs,
               c->E1[3]-c->E0[3], c->E0[3]^c->E1[3], c->smc, c->smc - v2_ref);
        if (fp) {
            fprintf(fp, "# rank=%d hw17=%d hw14=0 p_rhs=%d smc=%.2f gain=%+.2f dE19=%08x\n",
                    i+1, c->hw17, c->p_rhs, c->smc, c->smc - v2_ref, c->dE19);
            fprintf(fp, "A0 %08x %08x %08x %08x\n", c->A0[0], c->A0[1], c->A0[2], c->A0[3]);
            fprintf(fp, "A1 %08x %08x %08x %08x\n", c->A1[0], c->A1[1], c->A1[2], c->A1[3]);
            fprintf(fp, "E0 %08x %08x %08x %08x\n", c->E0[0], c->E0[1], c->E0[2], c->E0[3]);
            fprintf(fp, "E1 %08x %08x %08x %08x\n", c->E1[0], c->E1[1], c->E1[2], c->E1[3]);
        }
    }
    if (fp) fclose(fp);
}

int main(void) {
    struct timespec ts0, ts1; clock_gettime(CLOCK_MONOTONIC, &ts0);
    for (int b = 0; b < 32; b++)
        S1_ROW[b] = (1u << ((b + 6) % 32)) ^ (1u << ((b + 11) % 32)) ^ (1u << ((b + 25) % 32));
    pthread_t th[8]; int tids[8] = {0,1,2,3,4,5,6,7};
    for (int t = 0; t < 8; t++) pthread_create(&th[t], NULL, search_thr, &tids[t]);
    for (int t = 0; t < 8; t++) pthread_join(th[t], NULL);
    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double dt = (ts1.tv_sec - ts0.tv_sec) + 1e-9*(ts1.tv_nsec - ts0.tv_nsec);
    printf("[24b] 8-THREAD EXACT dE[18]==0 HARVEST DONE in %.2fs | V3_exact_hits=%llu (hw6=%d, hw7=%d) | b31_exact_hits=%llu (p_rhs=0:%d, p_rhs=1:%d)\n",
           dt, (unsigned long long)g_hits_v3, g_cnt_v3_6, g_cnt_v3_7,
           (unsigned long long)g_hits_b31, g_cnt_b31_p0, g_cnt_b31_p1);

    eval_and_save("V3 (b=30) hw17==6 EXACT dE18==0", "audit_scripts/v3_24b_hw6_de18zero.txt", g_v3_6, g_cnt_v3_6, -61.53);
    eval_and_save("V3 (b=30) hw17==7 EXACT dE18==0", "audit_scripts/v3_24b_hw7_de18zero.txt", g_v3_7, g_cnt_v3_7, -61.53);
    eval_and_save("b=31 MSB Route-B1 (p_rhs=0) EXACT dE18==0", "audit_scripts/b31_24b_p0_de18zero.txt", g_b31_p0, g_cnt_b31_p0, -61.53);
    eval_and_save("b=31 MSB Route-B2 (p_rhs=1 -> UNLOCKS R1_A16!!) EXACT dE18==0", "audit_scripts/b31_24b_p1_de18zero.txt", g_b31_p1, g_cnt_b31_p1, -61.53);
    return 0;
}
