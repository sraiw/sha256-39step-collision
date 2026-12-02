#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>

static inline uint32_t ror32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
static inline uint32_t S0(uint32_t x) { return ror32(x, 2) ^ ror32(x, 13) ^ ror32(x, 22); }
static inline uint32_t S1(uint32_t x) { return ror32(x, 6) ^ ror32(x, 11) ^ ror32(x, 25); }
static inline uint32_t s0(uint32_t x) { return ror32(x, 7) ^ ror32(x, 18) ^ (x >> 3); }
static inline uint32_t s1(uint32_t x) { return ror32(x, 17) ^ ror32(x, 19) ^ (x >> 10); }
static inline uint32_t CH(uint32_t e, uint32_t f, uint32_t g) { return (e & f) ^ ((~e) & g); }
static inline uint32_t MAJ(uint32_t a, uint32_t b, uint32_t c) { return (a & b) ^ (a & c) ^ (b & c); }
static inline uint32_t Q0(uint32_t u) { return s0(u) - u; }

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}
static inline uint64_t splitmix64(uint64_t *s) {
    uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline int min_hw_c6(uint32_t c6) {
    int p = __builtin_popcount(c6 & 0x7FFFFFFFu);
    int n = __builtin_popcount((0u - c6) & 0x7FFFFFFFu);
    uint32_t c3 = c6 & 0x7FFFFFFFu;
    int naf = __builtin_popcount(((c3 << 1) + c3) ^ c3);
    int m = p < n ? p : n;
    return naf < m ? naf : m;
}

static const uint32_t K39[39] = {
    0x428A2F98u,0x71374491u,0xB5C0FBCFu,0xE9B5DBA5u,0x3956C25Bu,0x59F111F1u,0x923F82A4u,0xAB1C5ED5u,
    0xD807AA98u,0x12835B01u,0x243185BEu,0x550C7DC3u,0x72BE5D74u,0x80DEB1FEu,0x9BDC06A7u,0xC19BF174u,
    0xE49B69C1u,0xEFBE4786u,0x0FC19DC6u,0x240CA1CCu,0x2DE92C6Fu,0x4A7484AAu,0x5CB0A9DCu,0x76F988DAu,
    0x983E5152u,0xA831C66Du,0xB00327C8u,0xBF597FC7u,0xC6E00BF3u,0xD5A79147u,0x06CA6351u,0x14292967u,
    0x27B70A85u,0x2E1B2138u,0x4D2C6DFCu,0x53380D13u,0x650A7354u,0x766A0ABBu,0x81C2C92Eu
};

/* EXACT V2 SPINE CONSTANTS (reserve_arsenal_v2/r39/experiments/r39tail.py) */
static const uint32_t BASE_A0[20] = {
    0x90ccc398u,0xd0a84bfdu,0x65c5bb49u,0xaa79ff87u,0xdc27bd7eu,0xedd22c6bu,0x4773552bu,0x251f3c14u,
    0x972ee2f4u,0x58bdaecbu,0x759f7065u,0xcc8f1219u,0x2af1c95eu,0xc76d0d7bu,0x25b9a00eu,0xca0aecd2u,
    0x5829bcdbu,0xbf5e1f93u,0xbd4f5653u,0x269f8f4fu
};
static const uint32_t BASE_E0[20] = {
    0xaa1ed4d5u,0xb1af5ec5u,0x4ff7998au,0xfac64fb6u,0x9aad52c2u,0x1009c407u,0xf02b08c9u,0x4c53ba63u,
    0x78ecacdfu,0xb56b936cu,0x5104937fu,0xf8608614u,0x85dbb23du,0xac230e77u,0x9e3b6fedu,0xff00f835u,
    0xbc4a3994u,0xa87dbd19u,0x9dca05a5u,0xd2c3ec33u
};
static const uint32_t BASE_A1[20] = {
    0x90ccc398u,0xd0a84bfdu,0x65c5bb49u,0xaa79ff87u,0xdc27bd7eu,0xedd22c6bu,0x4773552bu,0x251f3c14u,
    0x972ee2f4u,0x58bdaecbu,0x759f7065u,0xcc8f1219u,0x6af1c95eu,0xcfe71c5bu,0x25b9a00eu,0xca0aecd2u,
    0x5ce9bcdbu,0x96179b98u,0xfd4b5673u,0x36998e6fu
};
static const uint32_t BASE_E1[20] = {
    0xaa1ed4d5u,0xb1af5ec5u,0x4ff7998au,0xfac64fb6u,0x9aad52c2u,0x1009c407u,0xf02b08c9u,0x4c53ba63u,
    0x78ecacdfu,0xb56b936cu,0x5104937fu,0xf8608614u,0xc5dbb23du,0xa49b1e57u,0x3f1b2107u,0xb708f935u,
    0xf8883994u,0x82412611u,0x9dca05a5u,0xc2c3ec33u
};
static const uint32_t BASE_W0[16] = {
    0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
    0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu
};
static const uint32_t BASE_W1[16] = {
    0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
    0xe76f5fe2u,0x5633326du,0x9d603088u,0x06a64487u,0xa94ae11eu,0xb06304adu,0x43660038u,0xd80d950fu
};

static const uint32_t TARGET_W16 = 0xbca1c321u;
static const uint32_t TARGET_W17 = 0x71e9ba98u;
static const uint32_t D8 = 0x40000000u, T8 = 0x087FF000u;
static const uint32_t D9 = 0xF7801000u, T9 = 0x03010000u;
static const uint32_t D10 = 0xC0000000u, T10 = 0x087FF000u;

typedef struct {
    uint32_t e13_0, e13_1, e12_0, e12_1, e11;
    uint32_t a11, a10, a9, a8, a7, c6, w10_const;
    int diff, hwc6, sc, req_b30;
} Cand;

typedef struct {
    uint32_t e13_0, e13_1, e12_0, e12_1;
    uint32_t a11, a10, a9, a8;
    uint32_t w11_0_base, w11_1_base;
} Base12;

static Base12 g_bases[1024];
static int g_nbases = 0;
static const int E11_BITS[25] = {0,1,2,3,4,6,7,8,9,10,11,13,14,15,16,17,18,22,24,25,26,28,29,30,31};

typedef struct {
    int tid, nt;
    uint64_t n_valid;
    Cand top[64];
    int ntop;
} SearchArg;

static void *search_worker(void *vp) {
    SearchArg *arg = (SearchArg *)vp;
    uint32_t e11_0 = BASE_E0[11];
    uint32_t base_ds0_11 = s0(BASE_W1[11]) - s0(BASE_W0[11]);
    uint32_t lo = (uint32_t)(((uint64_t)arg->tid << 25) / (uint64_t)arg->nt);
    uint32_t hi = (uint32_t)(((uint64_t)(arg->tid + 1) << 25) / (uint64_t)arg->nt);
    arg->n_valid = 0; arg->ntop = 0;

    for (int bi = 0; bi < g_nbases; bi++) {
        Base12 b = g_bases[bi];
        uint32_t m_ch = ~b.e12_0;
        uint32_t na7_base = (0u - b.a11) + S0(b.a10) + MAJ(b.a10, b.a9, b.a8);
        uint32_t s0_a9 = S0(b.a9);

        for (uint32_t idx = lo; idx < hi; idx++) {
            uint32_t ne11 = e11_0;
            uint32_t m = idx;
            while (m) {
                int k = __builtin_ctz(m);
                ne11 ^= (1u << E11_BITS[k]);
                m &= m - 1u;
            }
            uint32_t w0 = b.w11_0_base - ne11;
            uint32_t w1 = b.w11_1_base - ne11;
            if ((s0(w1) - s0(w0)) != base_ds0_11) continue;
            arg->n_valid++;

            uint32_t na7 = na7_base + ne11;
            int diff = __builtin_popcount((b.a8 ^ na7) ^ m_ch);
            uint32_t c6 = b.a10 - s0_a9 - MAJ(b.a9, b.a8, na7);
            int hwc6 = min_hw_c6(c6);
            int sc = diff * 2 + hwc6 * 2;

            if (arg->ntop < 64) {
                uint32_t w10c = (BASE_E0[14] - b.a10) - c6 - S1(b.e13_0) - CH(b.e13_0, b.e12_0, ne11) - K39[10];
                arg->top[arg->ntop++] = (Cand){
                    b.e13_0, b.e13_1, b.e12_0, b.e12_1, ne11,
                    b.a11, b.a10, b.a9, b.a8, na7, c6, w10c, diff, hwc6, sc, (int)((ne11 >> 30) & 1u)
                };
            } else {
                int wi = 0;
                for (int k = 1; k < 64; k++) if (arg->top[k].sc > arg->top[wi].sc) wi = k;
                if (sc < arg->top[wi].sc) {
                    uint32_t w10c = (BASE_E0[14] - b.a10) - c6 - S1(b.e13_0) - CH(b.e13_0, b.e12_0, ne11) - K39[10];
                    arg->top[wi] = (Cand){
                        b.e13_0, b.e13_1, b.e12_0, b.e12_1, ne11,
                        b.a11, b.a10, b.a9, b.a8, na7, c6, w10c, diff, hwc6, sc, (int)((ne11 >> 30) & 1u)
                    };
                }
            }
        }
    }
    return NULL;
}

typedef struct { uint32_t key, cnt_v, cnt_vf10; } VEntry;
static VEntry g_ht[1 << 21];

static void measure_joint(Cand c, uint32_t N, uint32_t *out_v, uint32_t *out_cnt_v, uint32_t *out_cnt_vf10) {
    memset(g_ht, 0, sizeof(g_ht));
    uint64_t rng = 0xabcdef0123456789ULL;
    uint32_t best_slot = 0, best_vf10 = 0;
    for (uint32_t i = 0; i < N; i++) {
        uint32_t a2 = (uint32_t)splitmix64(&rng);
        if ((int)(((a2 + c.c6) >> 30) & 1u) != c.req_b30) continue;
        uint32_t v = MAJ(c.a8, c.a7, a2) - CH(c.e12_0, c.e11, a2 + c.c6);
        uint32_t w10 = c.w10_const - a2;
        int f10 = ((s0(w10 + D10) - s0(w10)) == T10);
        uint32_t h = (v * 2654435761u) >> 11;
        while (g_ht[h].cnt_v != 0 && g_ht[h].key != v) h = (h + 1) & ((1u << 21) - 1u);
        if (g_ht[h].cnt_v == 0) g_ht[h].key = v;
        g_ht[h].cnt_v++;
        if (f10) g_ht[h].cnt_vf10++;
        if (g_ht[h].cnt_vf10 > best_vf10) {
            best_vf10 = g_ht[h].cnt_vf10;
            best_slot = h;
        }
    }
    /* Read FINAL marginal cnt_v from best_slot after full loop (fixes R03 stale-count bug!) */
    *out_v = g_ht[best_slot].key;
    *out_cnt_v = g_ht[best_slot].cnt_v;
    *out_cnt_vf10 = g_ht[best_slot].cnt_vf10;
}

static void build_and_true_forward_18(
    const uint32_t cv[8], const Cand *c, uint32_t a0, uint32_t a1, uint32_t a2,
    uint32_t W_out[2][18], uint32_t A_out[2][22], uint32_t E_out[2][22])
{
    uint32_t A_t[2][20], E_t[2][20];
    for (int m = 0; m < 2; m++) {
        memcpy(A_t[m], m == 0 ? BASE_A0 : BASE_A1, 20 * sizeof(uint32_t));
        memcpy(E_t[m], m == 0 ? BASE_E0 : BASE_E1, 20 * sizeof(uint32_t));
        for (int j = 0; j < 4; j++) { A_t[m][3 - j] = cv[j]; E_t[m][3 - j] = cv[4 + j]; }
        A_t[m][4] = a0; A_t[m][5] = a1; A_t[m][6] = a2;
        A_t[m][7] = c->a7; A_t[m][8] = c->a8; A_t[m][9] = c->a9; A_t[m][10] = c->a10; A_t[m][11] = c->a11;
        E_t[m][11] = c->e11;
        E_t[m][12] = m == 0 ? c->e12_0 : c->e12_1;
        E_t[m][13] = m == 0 ? c->e13_0 : c->e13_1;
        for (int i = 0; i < 8; i++) {
            int idx = i + 4;
            uint32_t t2 = S0(A_t[m][idx-1]) + MAJ(A_t[m][idx-1], A_t[m][idx-2], A_t[m][idx-3]);
            uint32_t t1 = A_t[m][idx] - t2;
            E_t[m][idx] = A_t[m][idx-4] + t1;
        }
        for (int i = 0; i < 16; i++) {
            int idx = i + 4;
            uint32_t t1 = E_t[m][idx] - A_t[m][idx-4];
            W_out[m][i] = t1 - E_t[m][idx-4] - S1(E_t[m][idx-1])
                        - CH(E_t[m][idx-1], E_t[m][idx-2], E_t[m][idx-3]) - K39[i];
        }
        /* GENUINE FULL-FORWARD SHA-256 r = 0..17 FROM cv AND W_out[m][0..15]! */
        for (int j = 0; j < 4; j++) { A_out[m][3 - j] = cv[j]; E_out[m][3 - j] = cv[4 + j]; }
        for (int r = 0; r < 18; r++) {
            if (r >= 16)
                W_out[m][r] = s1(W_out[m][r-2]) + W_out[m][r-7] + s0(W_out[m][r-15]) + W_out[m][r-16];
            int idx = r + 4;
            uint32_t t1 = E_out[m][idx-4] + S1(E_out[m][idx-1]) + CH(E_out[m][idx-1], E_out[m][idx-2], E_out[m][idx-3]) + K39[r] + W_out[m][r];
            uint32_t t2 = S0(A_out[m][idx-1]) + MAJ(A_out[m][idx-1], A_out[m][idx-2], A_out[m][idx-3]);
            E_out[m][idx] = A_out[m][idx-4] + t1;
            A_out[m][idx] = t1 + t2;
        }
    }
}

#define Q0_SH 4
#define Q0_MASK ((1u << Q0_SH) - 1u)
#define Q0_N (1u << (32 - Q0_SH))
typedef struct { uint32_t s0, s1; uint8_t cnt; } QSlot;
static QSlot *g_q0 = NULL;

/* Deterministic 2-slot filtered subtable builder (includes u=0, zero CAS races!) */
static void build_q0_deterministic(void) {
    uint64_t u64;
    for (u64 = 0; u64 < (1ULL << 32); u64++) {
        uint32_t u = (uint32_t)u64;
        uint32_t y = Q0(u);
        if ((y & Q0_MASK) == 0u) {
            uint32_t idx = y >> Q0_SH;
            if (g_q0[idx].cnt == 0) { g_q0[idx].s0 = u; g_q0[idx].cnt = 1; }
            else if (g_q0[idx].cnt == 1) { g_q0[idx].s1 = u; g_q0[idx].cnt = 2; }
        }
    }
}

static int verify_prefix_state_complete(
    const uint32_t W[2][18], const uint32_t A[2][22], const uint32_t E[2][22],
    const uint32_t W_sfs[2][18], const uint32_t A_sfs[2][22], const uint32_t E_sfs[2][22])
{
    if (W[0][16] != TARGET_W16 || W[0][17] != TARGET_W17) return 0;
    for (int m = 0; m < 2; m++) {
        for (int k = 14; k < 22; k++) {
            if (A[m][k] != A_sfs[m][k]) return 0;
            if (E[m][k] != E_sfs[m][k]) return 0; /* Full E[14..21], including E[15] (R04) */
        }
        if (W[m][16] != W_sfs[m][16] || W[m][17] != W_sfs[m][17]) return 0;
    }
    for (int k = 0; k < 18; k++) /* Full dW[0..17] (R04) */
        if ((W[1][k] - W[0][k]) != (W_sfs[1][k] - W_sfs[0][k])) return 0;
    if ((s0(W[1][11]) - s0(W[0][11])) != (s0(W_sfs[1][11]) - s0(W_sfs[0][11]))) return 0;
    if ((s0(W[1][12]) - s0(W[0][12])) != (s0(W_sfs[1][12]) - s0(W_sfs[0][12]))) return 0;
    return 1;
}

typedef struct {
    int tid, nt;
    uint32_t cv[8], v_target, a2_ref;
    Cand c;
    uint32_t W_ref0_9, W_ref0_10, W14, W15;
    uint32_t W_sfs[2][18], A_sfs[2][22], E_sfs[2][22];
    uint64_t n_a0, n_w16, n_f9, n_pairs, n_jv, n_jv_ident, n_f8, n_f10, n_full, n_full_ident;
    int have_sample;
    uint32_t samp_cv[8], samp_w0[16], samp_w1[16];
} ScanArg;

static void *scan_worker(void *vp) {
    ScanArg *s = (ScanArg *)vp;
    uint32_t t2_0 = S0(s->cv[0]) + MAJ(s->cv[0], s->cv[1], s->cv[2]);
    uint32_t e0_base = s->cv[3] - t2_0;
    uint32_t k0 = (0u - t2_0 - s->cv[7] - S1(s->cv[4]) - CH(s->cv[4], s->cv[5], s->cv[6]) - K39[0]);
    uint32_t c_w16 = TARGET_W16 - s1(s->W14) - s->W_ref0_9 - k0 + s->cv[6] + K39[1];

    uint32_t lo = (uint32_t)(((uint64_t)s->tid << 32) / (uint64_t)s->nt);
    uint32_t hi = (uint32_t)(((uint64_t)(s->tid + 1) << 32) / (uint64_t)s->nt);
    uint64_t n_a0=0, n_w16=0, n_f9=0, n_pairs=0, n_jv=0, n_jv_ident=0, n_f8=0, n_f10=0, n_full=0, n_full_ident=0;
    s->have_sample = 0;

    for (uint32_t a0 = lo; ; a0++) {
        n_a0++;
        uint32_t e0 = a0 + e0_base;
        uint32_t f1 = S0(a0) + MAJ(a0, s->cv[0], s->cv[1]) + S1(e0) + CH(e0, s->cv[4], s->cv[5]);
        uint32_t g16 = c_w16 + f1 - a0;
        if ((g16 & Q0_MASK) == 0u) {
            QSlot qs1 = g_q0[g16 >> Q0_SH];
            uint32_t us[2] = { qs1.s0, qs1.s1 };
            for (int iu = 0; iu < (int)qs1.cnt; iu++) {
                uint32_t u = us[iu];
                n_w16++;
                uint32_t a1 = u + f1 + s->cv[6] + K39[1];
                uint32_t w9 = s->W_ref0_9 - a1;
                if ((s0(w9 + D9) - s0(w9)) != T9) continue;
                n_f9++;
                uint32_t e1 = s->cv[2] + a1 - S0(a0) - MAJ(a0, s->cv[0], s->cv[1]);
                uint32_t c2 = (0u - S0(a1) - MAJ(a1, a0, s->cv[0])) - s->cv[5] - S1(e1) - CH(e1, e0, s->cv[4]) - K39[2];
                uint32_t g17 = TARGET_W17 - s1(s->W15) - (s->W_ref0_10 + s->a2_ref) - c2 - u;
                if ((g17 & Q0_MASK) != 0u) continue;
                QSlot qs2 = g_q0[g17 >> Q0_SH];
                uint32_t w2s[2] = { qs2.s0, qs2.s1 };
                for (int iw = 0; iw < (int)qs2.cnt; iw++) {
                    uint32_t w2 = w2s[iw];
                    uint32_t a2 = w2 - c2;
                    n_pairs++;
                    if ((int)(((a2 + s->c.c6) >> 30) & 1u) != s->c.req_b30) continue;
                    if ((MAJ(s->c.a8, s->c.a7, a2) - CH(s->c.e12_0, s->c.e11, a2 + s->c.c6)) != s->v_target) continue;
                    n_jv++;

                    uint32_t W[2][18], A[2][22], E[2][22];
                    build_and_true_forward_18(s->cv, &s->c, a0, a1, a2, W, A, E);
                    int ident = verify_prefix_state_complete(W, A, E, s->W_sfs, s->A_sfs, s->E_sfs);
                    if (ident) n_jv_ident++;

                    int f8 = ((s0(W[0][8] + D8) - s0(W[0][8])) == T8);
                    int f10 = ((s0(W[0][10] + D10) - s0(W[0][10])) == T10);
                    if (f8) n_f8++;
                    if (f10) n_f10++;
                    if (f8 && f10) {
                        n_full++;
                        if (ident) {
                            n_full_ident++;
                            if (!s->have_sample) {
                                s->have_sample = 1;
                                memcpy(s->samp_cv, s->cv, 32);
                                memcpy(s->samp_w0, W[0], 64);
                                memcpy(s->samp_w1, W[1], 64);
                            }
                        }
                    }
                }
            }
        }
        if (a0 == hi - 1u) break;
    }
    s->n_a0=n_a0; s->n_w16=n_w16; s->n_f9=n_f9; s->n_pairs=n_pairs;
    s->n_jv=n_jv; s->n_jv_ident=n_jv_ident; s->n_f8=n_f8; s->n_f10=n_f10;
    s->n_full=n_full; s->n_full_ident=n_full_ident;
    return NULL;
}

int main(void) {
    double t0 = now_sec();
    uint32_t dE13 = BASE_E1[13] - BASE_E0[13];
    uint32_t base_ds0_12 = s0(BASE_W1[12]) - s0(BASE_W0[12]);
    uint32_t d9_base = (BASE_E1[13] - S1(BASE_E1[12])) - (BASE_E0[13] - S1(BASE_E0[12]));
    uint32_t base_dW10 = BASE_W1[10] - BASE_W0[10];
    uint32_t base_dW11 = BASE_W1[11] - BASE_W0[11];
    uint32_t base_dW12 = BASE_W1[12] - BASE_W0[12];

    /* Find E[12] bits that preserve dW10 & dW11 & dE12=0x40000000 */
    int e12_bits[32], ne12_bits = 0;
    for (int b = 0; b < 32; b++) {
        if (b == 30) continue;
        uint32_t e12_0 = BASE_E0[12] ^ (1u << b), e12_1 = BASE_E1[12] ^ (1u << b);
        if ((e12_1 - e12_0) != 0x40000000u) continue;
        uint32_t dw10 = (BASE_E1[14] - BASE_A1[10] - S1(BASE_E1[13]) - CH(BASE_E1[13], e12_1, BASE_E0[11]))
                      - (BASE_E0[14] - BASE_A0[10] - S1(BASE_E0[13]) - CH(BASE_E0[13], e12_0, BASE_E0[11]));
        uint32_t dw11 = (BASE_E1[15] - BASE_A1[11] - S1(BASE_E1[14]) - CH(BASE_E1[14], BASE_E1[13], e12_1))
                      - (BASE_E0[15] - BASE_A0[11] - S1(BASE_E0[14]) - CH(BASE_E0[14], BASE_E0[13], e12_0));
        if (dw10 == base_dW10 && dw11 == base_dW11) e12_bits[ne12_bits++] = b;
    }
    printf("=== [1] V2 SPINE 100%% FORWARD-CONSISTENT (E[13], E[12], E[11]) SEARCH ===\n");
    printf("  E[12] candidate bits preserving dW10 & dW11: %d bits\n", ne12_bits);

    static const int e13_bits[3] = {11, 18, 29};
    for (int m13 = 0; m13 < 8; m13++) {
        uint32_t e13_0 = BASE_E0[13];
        for (int j = 0; j < 3; j++) if ((m13 >> j) & 1) e13_0 ^= (1u << e13_bits[j]);
        uint32_t e13_1 = e13_0 + dE13;
        uint32_t a9_0 = e13_0 - BASE_A0[13] + S0(BASE_A0[12]) + MAJ(BASE_A0[12], BASE_A0[11], BASE_A0[10]);
        uint32_t a9_1 = e13_1 - BASE_A1[13] + S0(BASE_A1[12]) + MAJ(BASE_A1[12], BASE_A1[11], BASE_A1[10]);
        if (a9_0 != a9_1) continue;
        for (int m12 = 0; m12 < (1 << ne12_bits); m12++) {
            uint32_t e12_0 = BASE_E0[12], e12_1 = BASE_E1[12];
            for (int j = 0; j < ne12_bits; j++) if ((m12 >> j) & 1) {
                e12_0 ^= (1u << e12_bits[j]); e12_1 ^= (1u << e12_bits[j]);
            }
            if ((e12_1 - e12_0) != 0x40000000u) continue;
            if (((e13_1 - S1(e12_1)) - (e13_0 - S1(e12_0))) != d9_base) continue;
            uint32_t w12_0 = BASE_E0[16] - BASE_A0[12] - e12_0 - S1(BASE_E0[15]) - CH(BASE_E0[15], BASE_E0[14], e13_0) - K39[12];
            uint32_t w12_1 = BASE_E1[16] - BASE_A1[12] - e12_1 - S1(BASE_E1[15]) - CH(BASE_E1[15], BASE_E1[14], e13_1) - K39[12];
            if ((w12_1 - w12_0) != base_dW12 || (s0(w12_1) - s0(w12_0)) != base_ds0_12) continue;
            uint32_t dw10 = (BASE_E1[14] - BASE_A1[10] - S1(e13_1) - CH(e13_1, e12_1, BASE_E0[11]))
                          - (BASE_E0[14] - BASE_A0[10] - S1(e13_0) - CH(e13_0, e12_0, BASE_E0[11]));
            if (dw10 != base_dW10) continue;
            uint32_t w11_0_b = BASE_E0[15] - BASE_A0[11] - S1(BASE_E0[14]) - CH(BASE_E0[14], e13_0, e12_0) - K39[11];
            uint32_t w11_1_b = BASE_E1[15] - BASE_A1[11] - S1(BASE_E1[14]) - CH(BASE_E1[14], e13_1, e12_1) - K39[11];
            if ((w11_1_b - w11_0_b) != base_dW11) continue;
            uint32_t a8 = e12_0 - BASE_A0[12] + S0(BASE_A0[11]) + MAJ(BASE_A0[11], BASE_A0[10], a9_0);
            if (g_nbases < 1024)
                g_bases[g_nbases++] = (Base12){ e13_0, e13_1, e12_0, e12_1, BASE_A0[11], BASE_A0[10], a9_0, a8, w11_0_b, w11_1_b };
        }
    }
    printf("  Valid (E13, E12) bases = %d | scanning x 2^25 E[11]...\n", g_nbases);

    int nt = 8; pthread_t th[8]; SearchArg sargs[8];
    for (int i = 0; i < nt; i++) { sargs[i].tid = i; sargs[i].nt = nt; pthread_create(&th[i], NULL, search_worker, &sargs[i]); }
    uint64_t tot_valid = 0;
    Cand pool[512]; int npool = 0;
    for (int i = 0; i < nt; i++) {
        pthread_join(th[i], NULL);
        tot_valid += sargs[i].n_valid;
        for (int j = 0; j < sargs[i].ntop; j++) pool[npool++] = sargs[i].top[j];
    }
    for (int i = 0; i < npool; i++)
        for (int j = i + 1; j < npool; j++)
            if (pool[j].sc < pool[i].sc) { Cand tmp = pool[i]; pool[i] = pool[j]; pool[j] = tmp; }
    int eval_n = npool < 256 ? npool : 256;
    uint32_t best_cnt_vf10 = 0, best_cnt_v = 0; Cand win = pool[0]; uint32_t win_v = 0;
    for (int i = 0; i < eval_n; i++) {
        uint32_t v, cv_c, cvf_c;
        measure_joint(pool[i], 200000u, &v, &cv_c, &cvf_c);
        if (cvf_c > best_cnt_vf10) { best_cnt_vf10 = cvf_c; best_cnt_v = cv_c; win = pool[i]; win_v = v; }
    }
    measure_joint(win, 10000000u, &win_v, &best_cnt_v, &best_cnt_vf10);
    double best_pv = (double)best_cnt_v / 10000000.0;
    double best_pvf10 = (double)best_cnt_vf10 / 10000000.0;
    int raw_hw31 = __builtin_popcount(win.c6 & 0x7FFFFFFFu);
    printf("  Restricted search done in %.2fs | Counted valid tuples = %llu | Shortlisted & evaluated = %d | min_proxy_sc = %d\n",
           now_sec() - t0, (unsigned long long)tot_valid, eval_n, pool[0].sc);
    printf("  V2 BEST-FOUND FORWARD-CONSISTENT CANDIDATE (restricted E13/E12/E11 subspace):\n");
    printf("    E13=0x%08x E12=0x%08x E11=0x%08x (req_b30=%d)\n", win.e13_0, win.e12_0, win.e11, win.req_b30);
    printf("    A9=0x%08x A8=0x%08x A7=0x%08x c6=0x%08x\n", win.a9, win.a8, win.a7, win.c6);
    printf("    diff=%d | raw_hw_low31(c6)=%d | c6_proxy_weight=%d | mode v=0x%08x\n",
           win.diff, raw_hw31, win.hwc6, win_v);
    printf("    10M MC (fixed-winner final counts): cnt_v=%u (2^%.3f) | cnt_vf10=%u (2^%.3f) | F10|v=2^%.3f\n",
           best_cnt_v, log2(best_pv), best_cnt_vf10, log2(best_pvf10), log2(best_pvf10 / best_pv));

    /* Deterministic 2-slot filtered subtable (Q0_SH=4, includes u=0, zero CAS races) */
    g_q0 = (QSlot *)calloc(Q0_N, sizeof(QSlot));
    if (!g_q0) { fprintf(stderr, "OOM allocating g_q0\n"); return 2; }
    build_q0_deterministic();

    uint64_t vrng = 0x1122334455667788ULL;
    uint32_t a2_ref = 0;
    for (uint32_t i = 0; i < 100000000u; i++) {
        uint32_t a2 = (uint32_t)splitmix64(&vrng);
        if ((int)(((a2 + win.c6) >> 30) & 1u) == win.req_b30 && (MAJ(win.a8, win.a7, a2) - CH(win.e12_0, win.e11, a2 + win.c6)) == win_v) {
            a2_ref = a2; break;
        }
    }
    uint32_t cv_v2[8] = {0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u};
    Cand c_base = { BASE_E0[13], BASE_E1[13], BASE_E0[12], BASE_E1[12], BASE_E0[11], BASE_A0[11], BASE_A0[10], BASE_A0[9], BASE_A0[8], BASE_A0[7], 0, 0, 0, 0, 0, 0 };
    uint32_t W_sfs[2][18], A_sfs[2][22], E_sfs[2][22];
    build_and_true_forward_18(cv_v2, &c_base, BASE_A0[4], BASE_A0[5], BASE_A0[6], W_sfs, A_sfs, E_sfs);

    /* R04 Negative Mutation Regression Test: mutating E[15] MUST be rejected! */
    {
        uint32_t E_mut[2][22];
        memcpy(E_mut, E_sfs, sizeof(E_mut));
        E_mut[0][15] ^= 1u;
        if (verify_prefix_state_complete(W_sfs, A_sfs, E_mut, W_sfs, A_sfs, E_sfs) != 0) {
            fprintf(stderr, "FAIL: R04 negative mutation check did not reject E[15] corruption!\n");
            free(g_q0);
            return 3;
        }
    }

    uint64_t tot_a0=0, tot_w16=0, tot_f9=0, tot_pairs=0, tot_jv=0, tot_jv_ident=0, tot_f8=0, tot_f10=0, tot_full=0, tot_full_ident=0;
    int printed = 0;
    double ts = now_sec();
    for (int cvi = 0; cvi < 4; cvi++) {
        uint32_t cv[8]; for (int k = 0; k < 8; k++) cv[k] = (uint32_t)splitmix64(&vrng);
        uint32_t W_ref[2][18], A_ref[2][22], E_ref[2][22];
        build_and_true_forward_18(cv, &win, 0u, 0u, a2_ref, W_ref, A_ref, E_ref);
        ScanArg sarg[8];
        for (int i = 0; i < nt; i++) {
            sarg[i].tid = i; sarg[i].nt = nt;
            memcpy(sarg[i].cv, cv, 32);
            sarg[i].c = win; sarg[i].v_target = win_v; sarg[i].a2_ref = a2_ref;
            sarg[i].W_ref0_9 = W_ref[0][9]; sarg[i].W_ref0_10 = W_ref[0][10];
            sarg[i].W14 = W_ref[0][14]; sarg[i].W15 = W_ref[0][15];
            memcpy(sarg[i].W_sfs, W_sfs, sizeof(W_sfs));
            memcpy(sarg[i].A_sfs, A_sfs, sizeof(A_sfs));
            memcpy(sarg[i].E_sfs, E_sfs, sizeof(E_sfs));
            pthread_create(&th[i], NULL, scan_worker, &sarg[i]);
        }
        for (int i = 0; i < nt; i++) {
            pthread_join(th[i], NULL);
            tot_a0+=sarg[i].n_a0; tot_w16+=sarg[i].n_w16; tot_f9+=sarg[i].n_f9;
            tot_pairs+=sarg[i].n_pairs; tot_jv+=sarg[i].n_jv; tot_jv_ident+=sarg[i].n_jv_ident;
            tot_f8+=sarg[i].n_f8; tot_f10+=sarg[i].n_f10;
            tot_full+=sarg[i].n_full; tot_full_ident+=sarg[i].n_full_ident;
            if (sarg[i].have_sample && !printed) {
                printed = 1;
                printf("\n  LIVE SAMPLE HIT:\n    cv = [");
                for (int k = 0; k < 8; k++) printf("0x%08x%s", sarg[i].samp_cv[k], k<7?",":"");
                printf("]\n    w0 = [");
                for (int k = 0; k < 16; k++) printf("0x%08x%s", sarg[i].samp_w0[k], k<15?",":"");
                printf("]\n    w1 = [");
                for (int k = 0; k < 16; k++) printf("0x%08x%s", sarg[i].samp_w1[k], k<15?",":"");
                printf("]\n");
            }
        }
    }
    double dt = now_sec() - ts;
    double p_f9 = (double)tot_f9 / (double)tot_w16;
    /* Exact uniform-marginal conditional arithmetic (394875 / 2^43 = 2^-24.408963494) */
    double exact_prefix_log2 = log2(394875.0) - 43.0;
    printf("\n=== [2] LIVE 8-THREAD TRUE-FORWARD V2 VERIFICATION (%.2fs, %llu a0, deterministic 2-slot Q0_SH=4) ===\n",
           dt, (unsigned long long)tot_a0);
    printf("  W16=%llu | F9=%llu (2^%.3f) | pairs=%llu | v_match=%llu (2^%.3f)\n",
           (unsigned long long)tot_w16, (unsigned long long)tot_f9, log2(p_f9),
           (unsigned long long)tot_pairs, (unsigned long long)tot_jv, log2((double)tot_jv / (double)tot_pairs));
    printf("  COMPLETE TRUE-FWD IDENT (A[14..21], E[14..21], dW[0..17], ds0(W11,W12)): %llu / %llu\n",
           (unsigned long long)tot_jv_ident, (unsigned long long)tot_jv);
    printf("  F8=%llu | F10=%llu | FULL PREFIX HITS=%llu (COMPLETE IDENT=%llu/%llu)\n",
           (unsigned long long)tot_f8, (unsigned long long)tot_f10,
           (unsigned long long)tot_full, (unsigned long long)tot_full_ident, (unsigned long long)tot_full);
    printf("\n=== [3] CONDITIONAL ARITHMETIC (exact uniform marginals; see paper for mixing assumptions) ===\n");
    printf("  Exact uniform-marginal product (9/128)*(65/4096)*(675/2^24) = 394875 / 2^43 = 2^%.6f\n",
           exact_prefix_log2);
    printf("  R04 negative E[15] mutation regression: PASS\n");

    free(g_q0);
    if (tot_jv_ident != tot_jv || tot_full_ident != tot_full) {
        fprintf(stderr, "FAIL: Prefix identity mismatch detected!\n");
        return 1;
    }
    if (tot_full == 0) {
        fprintf(stderr, "NOT REPRODUCED: 0 full prefix hits observed.\n");
        return 1;
    }
    printf("\nverify_r39_live PASSED in %.2fs.\n", now_sec() - t0);
    return 0;
}
