/*
 * r39_algebraic_solver.c — Custom C Algebraic, Carry-DP, & GF(2) Solver for 39-Step SHA-256
 */
#include "r39_algebraic_solver.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

const uint32_t R39_K[24] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau
};
const uint32_t R39_V2_CV[8] = {
    0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u
};
static const uint32_t R39_V2_MX[16] = {
    0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
    0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu
};
static const uint32_t R39_V2_DL[16] = {
    0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0
};

uint32_t R39_V2_A0[26], R39_V2_A1[26], R39_V2_E0[26], R39_V2_E1[26], R39_V2_W0[22], R39_V2_W1[22];

/* Gate64 tables */
typedef struct {
    uint64_t m0[16], m1[16], m2[16], mo[16];
    uint64_t b0[4], b1[4], b2[4], bo[4];
} Gate64;
static Gate64 G_XOR3, G_MAJ, G_CH, G_XOR2;
static uint32_t S0_ROW[32], S1_ROW[32];
static int g_inited = 0;

static void build_gate64(Gate64 *G, int kind) {
    memset(G, 0, sizeof(*G));
    for (int t = 0; t < 64; t++) {
        int i0 = t & 3, i1 = (t >> 2) & 3, i2 = (t >> 4) & 3;
        int a0 = i0 & 1, a1 = (i0 >> 1) & 1;
        int b0 = i1 & 1, b1 = (i1 >> 1) & 1;
        int c0 = i2 & 1, c1 = (i2 >> 1) & 1;
        int o0 = 0, o1 = 0;
        if (kind == 0)      { o0 = a0 ^ b0 ^ c0; o1 = a1 ^ b1 ^ c1; }
        else if (kind == 1) { o0 = (a0 & b0) ^ (a0 & c0) ^ (b0 & c0); o1 = (a1 & b1) ^ (a1 & c1) ^ (b1 & c1); }
        else if (kind == 2) { o0 = (a0 & b0) ^ ((1 ^ a0) & c0); o1 = (a1 & b1) ^ ((1 ^ a1) & c1); }
        else                { if (i2 != 0) continue; o0 = a0 ^ b0; o1 = a1 ^ b1; }
        int io = o0 | (o1 << 1);
        uint64_t bit = 1ULL << t;
        G->b0[i0] |= bit; G->b1[i1] |= bit; G->b2[i2] |= bit; G->bo[io] |= bit;
    }
    for (int mask = 0; mask < 16; mask++) {
        for (int k = 0; k < 4; k++) if ((mask >> k) & 1) {
            G->m0[mask] |= G->b0[k]; G->m1[mask] |= G->b1[k];
            G->m2[mask] |= G->b2[k]; G->mo[mask] |= G->bo[k];
        }
    }
}

void r39_solver_global_init(void) {
    if (g_inited) return;
    for (int b = 0; b < 32; b++) {
        S0_ROW[b] = (1u << ((b + 2) & 31)) ^ (1u << ((b + 13) & 31)) ^ (1u << ((b + 22) & 31));
        S1_ROW[b] = (1u << ((b + 6) & 31)) ^ (1u << ((b + 11) & 31)) ^ (1u << ((b + 25) & 31));
    }
    build_gate64(&G_XOR3, 0); build_gate64(&G_MAJ, 1);
    build_gate64(&G_CH, 2);   build_gate64(&G_XOR2, 3);
    for (int i = 0; i < 16; i++) { R39_V2_W0[i] = R39_V2_MX[i]; R39_V2_W1[i] = R39_V2_MX[i] + R39_V2_DL[i]; }
    for (int i = 16; i < 22; i++) {
        R39_V2_W0[i] = r39_s1(R39_V2_W0[i-2]) + R39_V2_W0[i-7] + r39_s0(R39_V2_W0[i-15]) + R39_V2_W0[i-16];
        R39_V2_W1[i] = r39_s1(R39_V2_W1[i-2]) + R39_V2_W1[i-7] + r39_s0(R39_V2_W1[i-15]) + R39_V2_W1[i-16];
    }
    for (int j = 0; j < 4; j++) {
        R39_V2_A0[3-j] = R39_V2_A1[3-j] = R39_V2_CV[j];
        R39_V2_E0[3-j] = R39_V2_E1[3-j] = R39_V2_CV[4+j];
    }
    for (int r = 0; r < 22; r++) {
        int i = r + 4;
        uint32_t t10 = R39_V2_E0[i-4] + r39_S1(R39_V2_E0[i-1]) + r39_CH(R39_V2_E0[i-1],R39_V2_E0[i-2],R39_V2_E0[i-3]) + R39_K[r] + R39_V2_W0[r];
        R39_V2_E0[i] = R39_V2_A0[i-4] + t10;
        R39_V2_A0[i] = t10 + r39_S0(R39_V2_A0[i-1]) + r39_MAJ(R39_V2_A0[i-1],R39_V2_A0[i-2],R39_V2_A0[i-3]);
        uint32_t t11 = R39_V2_E1[i-4] + r39_S1(R39_V2_E1[i-1]) + r39_CH(R39_V2_E1[i-1],R39_V2_E1[i-2],R39_V2_E1[i-3]) + R39_K[r] + R39_V2_W1[r];
        R39_V2_E1[i] = R39_V2_A1[i-4] + t11;
        R39_V2_A1[i] = t11 + r39_S0(R39_V2_A1[i-1]) + r39_MAJ(R39_V2_A1[i-1],R39_V2_A1[i-2],R39_V2_A1[i-3]);
    }
    g_inited = 1;
}

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

/* Exact carry-free signed-bit extractor: solves (w0 + dmod) ^ w0 == xmask and (w0 & wm) == wv. */
static int solve_signed_bits(uint32_t xmask, uint32_t dmod, uint32_t *out_wm, uint32_t *out_wv) {
    uint8_t dp_reach[33] = {0};
    dp_reach[0] = 1u; /* c=0 */
    uint32_t dp_val[33][2]; memset(dp_val, 0, sizeof(dp_val));
    for (int b = 0; b < 32; b++) {
        uint32_t db = (dmod >> b) & 1u, xb = (xmask >> b) & 1u;
        for (int c = 0; c < 2; c++) if ((dp_reach[b] >> c) & 1u) {
            if (!xb) {
                int s0 = 0 + (int)db + c, s1 = 1 + (int)db + c;
                if (((s0 & 1) ^ 0) == 0 && ((s1 & 1) ^ 1) == 0 && (s0 >> 1) == (s1 >> 1)) {
                    int nc = s0 >> 1;
                    if (!((dp_reach[b+1] >> nc) & 1u)) {
                        dp_reach[b+1] |= (uint8_t)(1u << nc);
                        dp_val[b+1][nc] = dp_val[b][c];
                    }
                }
            } else {
                for (uint32_t wb = 0; wb < 2; wb++) {
                    int s = (int)wb + (int)db + c;
                    if (((s & 1) ^ (int)wb) == 1) {
                        int nc = s >> 1;
                        if (!((dp_reach[b+1] >> nc) & 1u)) {
                            dp_reach[b+1] |= (uint8_t)(1u << nc);
                            dp_val[b+1][nc] = dp_val[b][c] | (wb << b);
                        }
                    }
                }
            }
        }
    }
    if (!dp_reach[32]) return 0;
    *out_wm = xmask & 0x7FFFFFFFu;
    uint32_t v = (dp_reach[32] & 1u) ? dp_val[32][0] : dp_val[32][1];
    *out_wv = v & (*out_wm);
    return 1;
}

void r39_spec_init_v2(R39Spec *sp) {
    r39_solver_global_init();
    memset(sp, 0, sizeof(*sp));
    sp->is_b31 = 0;
    for (int i = 12; i <= 21; i++) {
        sp->dA[i] = R39_V2_A1[i] - R39_V2_A0[i]; sp->xA[i] = R39_V2_A0[i] ^ R39_V2_A1[i];
        sp->dE[i] = R39_V2_E1[i] - R39_V2_E0[i]; sp->xE[i] = R39_V2_E0[i] ^ R39_V2_E1[i];
    }
    for (int r = 8; r <= 17; r++) {
        sp->dW[r] = R39_V2_W1[r] - R39_V2_W0[r]; sp->xW[r] = R39_V2_W0[r] ^ R39_V2_W1[r];
    }
    sp->dw11 = sp->dW[11];
    sp->has_ds0_11 = 1;
    sp->d_s0W11 = r39_s0(R39_V2_W1[11]) - r39_s0(R39_V2_W0[11]);
    sp->d_s0W12 = r39_s0(R39_V2_W1[12]) - r39_s0(R39_V2_W0[12]);
    sp->d_s0W16 = r39_s0(R39_V2_W1[16]) - r39_s0(R39_V2_W0[16]);
    sp->d_s1W16 = r39_s1(R39_V2_W1[16]) - r39_s1(R39_V2_W0[16]);
    sp->d_s0W17 = r39_s0(R39_V2_W1[17]) - r39_s0(R39_V2_W0[17]);
    sp->d_s1W17 = r39_s1(R39_V2_W1[17]) - r39_s1(R39_V2_W0[17]);
}

void r39_spec_set_v3(R39Spec *sp,
                     const uint32_t dE13_16[4], uint32_t dA13, uint32_t dA16,
                     const uint32_t xE13_16[4], uint32_t xA13, uint32_t xA16,
                     const uint32_t dA18_20[3], const uint32_t xA18_20[3],
                     const uint32_t dE18_21[4], const uint32_t xE18_21[4]) {
    r39_spec_init_v2(sp);
    sp->dA[13] = dA13; sp->xA[13] = xA13;
    sp->dA[16] = dA16; sp->xA[16] = xA16;
    for (int k = 0; k < 4; k++) { sp->dE[13+k] = dE13_16[k]; sp->xE[13+k] = xE13_16[k]; }
    for (int k = 0; k < 3; k++) { sp->dA[18+k] = dA18_20[k]; sp->xA[18+k] = xA18_20[k]; }
    for (int k = 0; k < 4; k++) { sp->dE[18+k] = dE18_21[k]; sp->xE[18+k] = xE18_21[k]; }
}

void r39_spec_set_b31(R39Spec *sp, uint32_t dw11,
                      const uint32_t dE13_16[4], uint32_t dA13, uint32_t dA16,
                      const uint32_t xE13_16[4], uint32_t xA13, uint32_t xA16,
                      const uint32_t dA18_20[3], const uint32_t xA18_20[3],
                      const uint32_t dE19_21[3], const uint32_t xE19_21[3]) {
    r39_solver_global_init();
    memset(sp, 0, sizeof(*sp));
    sp->is_b31 = 1;
    sp->dw11 = dw11;
    sp->dA[12] = 0x80000000u; sp->xA[12] = 0x80000000u;
    sp->dE[12] = 0x80000000u; sp->xE[12] = 0x80000000u;
    sp->dA[13] = dA13; sp->xA[13] = xA13;
    sp->dA[16] = dA16; sp->xA[16] = xA16;
    for (int k = 0; k < 4; k++) { sp->dE[13+k] = dE13_16[k]; sp->xE[13+k] = xE13_16[k]; }
    for (int k = 0; k < 3; k++) { sp->dA[18+k] = dA18_20[k]; sp->xA[18+k] = xA18_20[k]; }
    for (int k = 0; k < 3; k++) { sp->dE[19+k] = dE19_21[k]; sp->xE[19+k] = xE19_21[k]; }
    sp->dW[8]  = 0x80000000u; sp->xW[8]  = 0x80000000u;
    sp->dW[9]  = 0xef002000u; sp->xW[9]  = 0x11002000u;
    sp->dW[10] = 0x80000000u; sp->xW[10] = 0x80000000u;
    sp->dW[11] = dw11;
    sp->dW[12] = 0xffdfd000u; sp->xW[12] = 0x00205000u;
    sp->dW[16] = 0xef002000u; sp->xW[16] = 0x11002000u;
    sp->dW[17] = 0x80000000u; sp->xW[17] = 0x80000000u;
    sp->has_ds0_11 = 0;
    sp->d_s0W12 = (uint32_t)(-(int32_t)dw11);
    sp->d_s0W16 = (uint32_t)(-0x06020000);
    sp->d_s1W16 = (uint32_t)(-(int32_t)dw11);
    sp->d_s0W17 = 0x10ffe000u;
    sp->d_s1W17 = (uint32_t)(-0xffdfd000);
}

int r39_verify_witness(const R39Spec *sp, const R39Witness *w, int check_w_lin_mask,
                       char *err_buf, size_t err_cap) {
    #define VFAIL(fmt, ...) do { \
        if (err_buf && err_cap) snprintf(err_buf, err_cap, fmt, ##__VA_ARGS__); \
        return 0; \
    } while (0)
    for (int idx = 11; idx <= 21; idx++) {
        uint32_t t20 = r39_S0(w->A0[idx-1]) + r39_MAJ(w->A0[idx-1], w->A0[idx-2], w->A0[idx-3]);
        if (w->E0[idx] + t20 != w->A0[idx-4] + w->A0[idx]) VFAIL("AE0 link %d", idx);
        uint32_t t21 = r39_S0(w->A1[idx-1]) + r39_MAJ(w->A1[idx-1], w->A1[idx-2], w->A1[idx-3]);
        if (w->E1[idx] + t21 != w->A1[idx-4] + w->A1[idx]) VFAIL("AE1 link %d", idx);
    }
    if (w->A0[10] != w->A1[10] || w->A0[11] != w->A1[11] ||
        w->A0[14] != w->A1[14] || w->A0[15] != w->A1[15] || w->A0[21] != w->A1[21])
        VFAIL("zero-dA mismatch");
    if (w->E0[11] != w->E1[11]) VFAIL("dE11 != 0");
    if (sp->is_b31) {
        if ((w->A1[12] - w->A0[12]) != 0x80000000u || (w->E1[12] - w->E0[12]) != 0x80000000u)
            VFAIL("b31 r8 A12/E12");
        if (w->E0[18] != w->E1[18]) VFAIL("b31 dE18 != 0");
    } else {
        if ((w->A1[12] - w->A0[12]) != 0x40000000u || (w->E1[12] - w->E0[12]) != 0x40000000u)
            VFAIL("v3 r8 A12/E12");
    }
    if (((w->E1[13] - r39_S1(w->E1[12])) - (w->E0[13] - r39_S1(w->E0[12]))) != sp->dW[9])
        VFAIL("dW9");
    if (((w->E1[14] - r39_S1(w->E1[13]) - r39_CH(w->E1[13],w->E1[12],w->E1[11])) -
         (w->E0[14] - r39_S1(w->E0[13]) - r39_CH(w->E0[13],w->E0[12],w->E0[11]))) != sp->dW[10])
        VFAIL("dW10");
    for (int r = 11; r <= 17; r++) {
        int i = r + 4;
        uint32_t w0 = w->E0[i] - w->A0[i-4] - w->E0[i-4] - r39_S1(w->E0[i-1])
                    - r39_CH(w->E0[i-1],w->E0[i-2],w->E0[i-3]) - R39_K[r];
        uint32_t w1 = w->E1[i] - w->A1[i-4] - w->E1[i-4] - r39_S1(w->E1[i-1])
                    - r39_CH(w->E1[i-1],w->E1[i-2],w->E1[i-3]) - R39_K[r];
        if ((w1 - w0) != sp->dW[r]) VFAIL("dW%d", r);
        if (check_w_lin_mask) {
            if (r == 11 && sp->has_ds0_11 && ((r39_s0(w1) - r39_s0(w0)) != sp->d_s0W11)) VFAIL("ds0_11");
            if (r == 12 && ((r39_s0(w1) - r39_s0(w0)) != sp->d_s0W12)) VFAIL("ds0_12");
            if (r == 16 && (((r39_s0(w1) - r39_s0(w0)) != sp->d_s0W16) ||
                            ((r39_s1(w1) - r39_s1(w0)) != sp->d_s1W16))) VFAIL("ds16");
            if (r == 17 && (((r39_s0(w1) - r39_s0(w0)) != sp->d_s0W17) ||
                            ((r39_s1(w1) - r39_s1(w0)) != sp->d_s1W17))) VFAIL("ds17");
        }
    }
    uint32_t de18 = (w->A1[18] + w->E1[18] + r39_S1(w->E1[21]) + r39_CH(w->E1[21],w->E1[20],w->E1[19]))
                  - (w->A0[18] + w->E0[18] + r39_S1(w->E0[21]) + r39_CH(w->E0[20+1],w->E0[20],w->E0[19]));
    if (de18 != 0u) VFAIL("r18 de=%08x", de18);
    uint32_t da18_need = sp->is_b31 ? 0x80000000u : 0xc0000000u;
    uint32_t da18 = (r39_MAJ(w->A1[21],w->A1[20],w->A1[19]) - r39_MAJ(w->A0[21],w->A0[20],w->A0[19]))
                  - (w->A1[18] - w->A0[18]);
    if (da18 != da18_need) VFAIL("r18 da=%08x", da18);
    if (err_buf && err_cap) snprintf(err_buf, err_cap, "EXACT_PASS");
    return 1;
    #undef VFAIL
}

/* ==================== Gate64 & Multi-Operand Signed/Concrete Carry DP ==================== */
#define C_OFF 6
#define C_ALL 0x1FFFu

static inline uint8_t gc_to_sd(uint8_t g, int sgn) {
    uint8_t m = 0;
    if (g & R39_GC_EQ) m |= 2u;
    if (sgn > 0) { if (g & R39_GC_n) m |= 1u; if (g & R39_GC_u) m |= 4u; }
    else         { if (g & R39_GC_u) m |= 1u; if (g & R39_GC_n) m |= 4u; }
    return m;
}
static inline uint8_t sd_to_gc(uint8_t g, uint8_t sd, int sgn) {
    uint8_t keep = 0;
    if (sd & 2u) keep |= R39_GC_EQ;
    if (sgn > 0) { if (sd & 1u) keep |= R39_GC_n; if (sd & 4u) keep |= R39_GC_u; }
    else         { if (sd & 1u) keep |= R39_GC_u; if (sd & 4u) keep |= R39_GC_n; }
    return g & keep;
}
static inline uint32_t conv_sd(uint32_t mask, uint8_t sd) {
    uint32_t out = 0;
    if (sd & 1u) out |= (mask >> 1);
    if (sd & 2u) out |= mask;
    if (sd & 4u) out |= (mask << 1);
    return out;
}
static inline uint16_t compress_even_to_carry(uint32_t sum_m) {
    uint32_t y = sum_m & 0x01555555u;
    y = (y | (y >> 1)) & 0x01333333u;
    y = (y | (y >> 2)) & 0x010F0F0Fu;
    return (uint16_t)((y & 0xFu) | (((y >> 8) & 0xFu) << 4) | (((y >> 16) & 0xFu) << 8) | (((y >> 24) & 1u) << 12));
}
static inline uint32_t expand_carry_to_even(uint16_t cm) {
    uint32_t y = (uint32_t)cm;
    uint32_t z = (y & 0xFu) | (((y >> 4) & 0xFu) << 8) | (((y >> 8) & 0xFu) << 16) | (((y >> 12) & 1u) << 24);
    z = (z | (z << 2)) & 0x01333333u;
    z = (z | (z << 1)) & 0x01555555u;
    return z;
}

static int prop_sd_dp(int nt, uint8_t sd_mat[32][6], uint32_t rhs, uint8_t out_sd[32][6]) {
    uint16_t fwd[33];
    fwd[0] = (uint16_t)(1u << C_OFF);
    for (int b = 0; b < 32; b++) {
        uint32_t cur = ((uint32_t)fwd[b]) << 6;
        if ((rhs >> b) & 1u) cur >>= 1;
        for (int j = 0; j < nt; j++) cur = conv_sd(cur, sd_mat[b][j]);
        uint16_t nf = compress_even_to_carry(cur);
        if (!nf) return 0;
        fwd[b + 1] = nf;
    }
    uint16_t bwd = C_ALL;
    for (int b = 31; b >= 0; b--) {
        uint32_t tgt = expand_carry_to_even(bwd);
        if ((rhs >> b) & 1u) tgt <<= 1;
        uint32_t pref[7];
        pref[0] = ((uint32_t)fwd[b]) << 6;
        for (int j = 0; j < nt; j++) pref[j + 1] = conv_sd(pref[j], sd_mat[b][j]);
        uint32_t suff = tgt;
        for (int j = nt - 1; j >= 0; j--) {
            uint8_t sd = sd_mat[b][j], nsd = 0;
            if ((sd & 1u) && ((pref[j] >> 1) & suff)) nsd |= 1u;
            if ((sd & 2u) && (pref[j] & suff))        nsd |= 2u;
            if ((sd & 4u) && ((pref[j] << 1) & suff)) nsd |= 4u;
            if (!nsd) return 0;
            out_sd[b][j] = nsd;
            uint8_t neg_sd = (uint8_t)((nsd & 2u) | ((nsd & 1u) << 2) | ((nsd & 4u) >> 2));
            suff = conv_sd(suff, neg_sd);
        }
        uint16_t nb = (uint16_t)((suff >> 6) & fwd[b]);
        if (!nb) return 0;
        bwd = nb;
    }
    return 1;
}

int r39_prop_modsum_gc(int nt, R39WGC **terms, const int *sgns, uint32_t rhs, int *chg) {
    uint8_t sd_in[32][6], sd_out[32][6];
    for (int b = 0; b < 32; b++) {
        for (int j = 0; j < nt; j++) {
            sd_in[b][j] = gc_to_sd(terms[j]->b[b], sgns[j]);
            if (!sd_in[b][j]) return 0;
        }
    }
    if (!prop_sd_dp(nt, sd_in, rhs, sd_out)) return 0;
    for (int b = 0; b < 32; b++) {
        for (int j = 0; j < nt; j++) {
            if (sd_out[b][j] != sd_in[b][j]) {
                uint8_t ng = sd_to_gc(terms[j]->b[b], sd_out[b][j], sgns[j]);
                if (!ng) return 0;
                if (ng != terms[j]->b[b]) { terms[j]->b[b] = ng; if (chg) *chg = 1; }
            }
        }
    }
    return 1;
}

int r39_prop_concsum(int nt, uint32_t *fix_m[], uint32_t *fix_v[], const int *sgns,
                     uint32_t rhs, int *chg) {
    uint8_t sd_in[32][6], sd_out[32][6];
    for (int b = 0; b < 32; b++) {
        for (int j = 0; j < nt; j++) {
            int fixed = (int)((*fix_m[j] >> b) & 1u);
            uint8_t bitmask = fixed ? (uint8_t)(1u << ((*fix_v[j] >> b) & 1u)) : 3u;
            uint8_t sd = 0;
            if (sgns[j] > 0) { if (bitmask & 1u) sd |= 2u; if (bitmask & 2u) sd |= 4u; }
            else             { if (bitmask & 1u) sd |= 2u; if (bitmask & 2u) sd |= 1u; }
            sd_in[b][j] = sd;
        }
    }
    if (!prop_sd_dp(nt, sd_in, rhs, sd_out)) return 0;
    for (int b = 0; b < 32; b++) {
        for (int j = 0; j < nt; j++) {
            if (sd_out[b][j] != sd_in[b][j]) {
                uint8_t nsd = sd_out[b][j];
                if (nsd == 2u && !((*fix_m[j] >> b) & 1u)) {
                    *fix_m[j] |= (1u << b); *fix_v[j] &= ~(1u << b);
                    if (chg) *chg = 1;
                } else if ((nsd == 4u || nsd == 1u) && !((*fix_m[j] >> b) & 1u)) {
                    *fix_m[j] |= (1u << b); *fix_v[j] |= (1u << b);
                    if (chg) *chg = 1;
                }
            }
        }
    }
    return 1;
}

static inline uint8_t proj4(uint64_t v, const uint64_t b[4]) {
    return (uint8_t)(((v & b[0]) ? 1u : 0u) | ((v & b[1]) ? 2u : 0u) |
                     ((v & b[2]) ? 4u : 0u) | ((v & b[3]) ? 8u : 0u));
}
static inline int prop_gate3(const Gate64 *G, uint8_t *g0, uint8_t *g1, uint8_t *g2, uint8_t *go, int *chg) {
    uint64_t v = G->m0[*g0] & G->m1[*g1] & G->m2[*g2] & G->mo[*go];
    if (!v) return 0;
    uint8_t n0 = proj4(v, G->b0), n1 = proj4(v, G->b1), n2 = proj4(v, G->b2), no = proj4(v, G->bo);
    if (n0 != *g0) { *g0 = n0; if (chg) *chg = 1; }
    if (n1 != *g1) { *g1 = n1; if (chg) *chg = 1; }
    if (n2 != *g2) { *g2 = n2; if (chg) *chg = 1; }
    if (no != *go) { *go = no; if (chg) *chg = 1; }
    return 1;
}
static inline int prop_xor2(uint8_t *g0, uint8_t *g1, uint8_t *go, int *chg) {
    uint64_t v = G_XOR2.m0[*g0] & G_XOR2.m1[*g1] & G_XOR2.mo[*go];
    if (!v) return 0;
    uint8_t n0 = proj4(v, G_XOR2.b0), n1 = proj4(v, G_XOR2.b1), no = proj4(v, G_XOR2.bo);
    if (n0 != *g0) { *g0 = n0; if (chg) *chg = 1; }
    if (n1 != *g1) { *g1 = n1; if (chg) *chg = 1; }
    if (no != *go) { *go = no; if (chg) *chg = 1; }
    return 1;
}
static int prop_S0(R39WGC *x, R39WGC *o, int *c) {
    for (int i=0;i<32;i++) if (!prop_gate3(&G_XOR3,&x->b[(i+2)&31],&x->b[(i+13)&31],&x->b[(i+22)&31],&o->b[i],c)) return 0; return 1;
}
static int prop_S1(R39WGC *x, R39WGC *o, int *c) {
    for (int i=0;i<32;i++) if (!prop_gate3(&G_XOR3,&x->b[(i+6)&31],&x->b[(i+11)&31],&x->b[(i+25)&31],&o->b[i],c)) return 0; return 1;
}
static int prop_s0(R39WGC *x, R39WGC *o, int *c) {
    for (int i=0;i<29;i++) if (!prop_gate3(&G_XOR3,&x->b[(i+7)&31],&x->b[(i+18)&31],&x->b[i+3],&o->b[i],c)) return 0;
    for (int i=29;i<32;i++) if (!prop_xor2(&x->b[(i+7)&31],&x->b[(i+18)&31],&o->b[i],c)) return 0; return 1;
}
static int prop_s1(R39WGC *x, R39WGC *o, int *c) {
    for (int i=0;i<22;i++) if (!prop_gate3(&G_XOR3,&x->b[(i+17)&31],&x->b[(i+19)&31],&x->b[i+10],&o->b[i],c)) return 0;
    for (int i=22;i<32;i++) if (!prop_xor2(&x->b[(i+17)&31],&x->b[(i+19)&31],&o->b[i],c)) return 0; return 1;
}
static int prop_MAJ(R39WGC *a, R39WGC *b, R39WGC *cc, R39WGC *o, int *c) {
    for (int i=0;i<32;i++) if (!prop_gate3(&G_MAJ,&a->b[i],&b->b[i],&cc->b[i],&o->b[i],c)) return 0; return 1;
}
static int prop_CH(R39WGC *e, R39WGC *f, R39WGC *g, R39WGC *o, int *c) {
    for (int i=0;i<32;i++) if (!prop_gate3(&G_CH,&e->b[i],&f->b[i],&g->b[i],&o->b[i],c)) return 0; return 1;
}

static int apply_gc_pin(R39WGC *w, uint32_t xmask, uint32_t dmod, int *chg) {
    for (int b = 0; b < 32; b++) {
        uint8_t req = ((xmask >> b) & 1u) ? R39_GC_DF : R39_GC_EQ;
        if ((w->b[b] & req) != w->b[b]) { w->b[b] &= req; if (!w->b[b]) return 0; if (chg) *chg = 1; }
    }
    uint32_t wm = 0, wv = 0;
    if (solve_signed_bits(xmask, dmod, &wm, &wv)) {
        for (int b = 0; b < 32; b++) if ((wm >> b) & 1u) {
            uint8_t req = ((wv >> b) & 1u) ? R39_GC_n : R39_GC_u;
            if ((w->b[b] & req) != w->b[b]) { w->b[b] &= req; if (!w->b[b]) return 0; if (chg) *chg = 1; }
        }
    }
    R39WGC *t[1] = { w }; int s[1] = { +1 };
    return r39_prop_modsum_gc(1, t, s, dmod, chg);
}

int r39_diff_check_spec(const R39Spec *sp, int r_max, int pin17_xd,
                        uint32_t dA17, uint32_t xA17, uint32_t dE17, uint32_t xE17,
                        R39DiffState *out_ds) {
    r39_solver_global_init();
    R39DiffState st;
    memset(&st, R39_GC_ANY, sizeof(st));
    int chg_init = 0;
    for (int i = 7; i <= 11; i++) memset(st.A[i].b, R39_GC_EQ, 32);
    memset(st.A[14].b, R39_GC_EQ, 32); memset(st.A[15].b, R39_GC_EQ, 32); memset(st.A[21].b, R39_GC_EQ, 32);
    memset(st.E[11].b, R39_GC_EQ, 32);
    if (sp->is_b31) memset(st.E[18].b, R39_GC_EQ, 32);
    for (int r = 13; r <= 15; r++) memset(st.W[r].b, R39_GC_EQ, 32);
    for (int r = 18; r <= r_max; r++) memset(st.W[r].b, R39_GC_EQ, 32);

    if (sp->is_b31) {
        memset(st.A[12].b, R39_GC_EQ, 32); st.A[12].b[31] = R39_GC_DF;
        memset(st.E[12].b, R39_GC_EQ, 32); st.E[12].b[31] = R39_GC_DF;
        if (r_max >= 18) {
            memset(st.A[22].b, R39_GC_EQ, 32); st.A[22].b[31] = R39_GC_DF;
            memset(st.E[22].b, R39_GC_EQ, 32);
        }
    } else {
        memset(st.A[12].b, R39_GC_EQ, 32); st.A[12].b[30] = R39_GC_u;
        memset(st.E[12].b, R39_GC_EQ, 32); st.E[12].b[30] = R39_GC_u;
        if (r_max >= 18) {
            if (!apply_gc_pin(&st.A[22], 0x40000000u, 0xc0000000u, &chg_init)) return 0;
            memset(st.E[22].b, R39_GC_EQ, 32);
        }
    }

    const int a_idxs[5] = { 13, 16, 18, 19, 20 };
    for (int k = 0; k < 5; k++) if (!apply_gc_pin(&st.A[a_idxs[k]], sp->xA[a_idxs[k]], sp->dA[a_idxs[k]], &chg_init)) return 0;
    const int e_idxs[8] = { 13, 14, 15, 16, 18, 19, 20, 21 };
    for (int k = 0; k < 8; k++) {
        int ei = e_idxs[k];
        if (sp->is_b31 && ei == 18) continue;
        if (!apply_gc_pin(&st.E[ei], sp->xE[ei], sp->dE[ei], &chg_init)) return 0;
    }
    if (pin17_xd) {
        if (!apply_gc_pin(&st.A[17], xA17, dA17, &chg_init)) return 0;
        if (!apply_gc_pin(&st.E[17], xE17, dE17, &chg_init)) return 0;
    }
    if (!apply_gc_pin(&st.W[12], sp->xW[12], sp->dW[12], &chg_init)) return 0;
    if (!apply_gc_pin(&st.W[16], sp->xW[16], sp->dW[16], &chg_init)) return 0;
    if (!apply_gc_pin(&st.W[17], sp->xW[17], sp->dW[17], &chg_init)) return 0;

    static const int sgn_ae[5]  = { +1, +1, +1, -1, -1 };
    static const int sgn_e5[5]  = { +1, -1, -1, -1, -1 };
    static const int sgn_e6[6]  = { +1, -1, -1, -1, -1, -1 };
    static const int sgn_r9[2]  = { +1, -1 };
    static const int sgn_r10[3] = { +1, -1, -1 };

    int chg = 1, iter = 0;
    while (chg && iter++ < 96) {
        chg = 0;
        if (sp->has_ds0_11) {
            if (!prop_s0(&st.W[11], &st.s0W11, &chg)) return 0;
            R39WGC *t[1] = { &st.s0W11 }; int s[1] = { +1 };
            if (!r39_prop_modsum_gc(1, t, s, sp->d_s0W11, &chg)) return 0;
        }
        if (!prop_s0(&st.W[12], &st.s0W12, &chg)) return 0;
        { R39WGC *t[1]={&st.s0W12}; int s[1]={+1}; if (!r39_prop_modsum_gc(1,t,s,sp->d_s0W12,&chg)) return 0; }
        if (!prop_s0(&st.W[16], &st.s0W16, &chg)) return 0;
        { R39WGC *t[1]={&st.s0W16}; int s[1]={+1}; if (!r39_prop_modsum_gc(1,t,s,sp->d_s0W16,&chg)) return 0; }
        if (!prop_s1(&st.W[16], &st.s1W16, &chg)) return 0;
        { R39WGC *t[1]={&st.s1W16}; int s[1]={+1}; if (!r39_prop_modsum_gc(1,t,s,sp->d_s1W16,&chg)) return 0; }
        if (!prop_s0(&st.W[17], &st.s0W17, &chg)) return 0;
        { R39WGC *t[1]={&st.s0W17}; int s[1]={+1}; if (!r39_prop_modsum_gc(1,t,s,sp->d_s0W17,&chg)) return 0; }
        if (!prop_s1(&st.W[17], &st.s1W17, &chg)) return 0;
        { R39WGC *t[1]={&st.s1W17}; int s[1]={+1}; if (!r39_prop_modsum_gc(1,t,s,sp->d_s1W17,&chg)) return 0; }

        for (int r = 8; r <= r_max; r++) {
            int k = r - 8, i = r + 4;
            if (!prop_S0(&st.A[i-1], &st.S0A[k], &chg)) return 0;
            if (!prop_MAJ(&st.A[i-1], &st.A[i-2], &st.A[i-3], &st.MJA[k], &chg)) return 0;
            R39WGC *tae[5] = { &st.E[i], &st.S0A[k], &st.MJA[k], &st.A[i-4], &st.A[i] };
            if (!r39_prop_modsum_gc(5, tae, sgn_ae, 0u, &chg)) return 0;

            if (r >= 11) {
                if (!prop_S1(&st.E[i-1], &st.S1E[k], &chg)) return 0;
                if (!prop_CH(&st.E[i-1], &st.E[i-2], &st.E[i-3], &st.CHE[k], &chg)) return 0;
                if (r == 11 || r == 12 || r == 16 || r == 17) {
                    R39WGC *te6[6] = { &st.E[i], &st.A[i-4], &st.E[i-4], &st.S1E[k], &st.CHE[k], &st.W[r] };
                    if (!r39_prop_modsum_gc(6, te6, sgn_e6, 0u, &chg)) return 0;
                    R39WGC *te5[5] = { &st.E[i], &st.A[i-4], &st.E[i-4], &st.S1E[k], &st.CHE[k] };
                    if (!r39_prop_modsum_gc(5, te5, sgn_e5, sp->dW[r], &chg)) return 0;
                } else {
                    R39WGC *te5[5] = { &st.E[i], &st.A[i-4], &st.E[i-4], &st.S1E[k], &st.CHE[k] };
                    if (!r39_prop_modsum_gc(5, te5, sgn_e5, 0u, &chg)) return 0;
                }
            } else if (r == 9) {
                if (!prop_S1(&st.E[12], &st.S1E[1], &chg)) return 0;
                R39WGC *t9[2] = { &st.E[13], &st.S1E[1] };
                if (!r39_prop_modsum_gc(2, t9, sgn_r9, sp->dW[9], &chg)) return 0;
            } else if (r == 10) {
                if (!prop_S1(&st.E[13], &st.S1E[2], &chg)) return 0;
                if (!prop_CH(&st.E[13], &st.E[12], &st.E[11], &st.CHE[2], &chg)) return 0;
                R39WGC *t10[3] = { &st.E[14], &st.S1E[2], &st.CHE[2] };
                if (!r39_prop_modsum_gc(3, t10, sgn_r10, sp->dW[10], &chg)) return 0;
            }
        }
    }
    if (out_ds) *out_ds = st;
    return 1;
}

/* ==================== True-Joint 50-State Bit-DP & Inline GF(2) ==================== */
int r39_solve_gf2_lin(const uint32_t *ROW, uint32_t u_mask, uint32_t u_val,
                      uint32_t s_mask, uint32_t s_val, uint32_t rnd, uint32_t *out_u) {
    uint32_t piv_m[32] = {0}; int piv_r[32] = {0}, is_piv[32] = {0};
    for (int b = 0; b < 32; b++) if ((u_mask >> b) & 1u) {
        uint32_t m = 1u << b; int r = (int)((u_val >> b) & 1u);
        for (int k = 31; k >= 0; k--) if (((m >> k) & 1u) && is_piv[k]) { m ^= piv_m[k]; r ^= piv_r[k]; }
        if (m == 0u) { if (r) return 0; }
        else { int hb = 31 - __builtin_clz(m); is_piv[hb] = 1; piv_m[hb] = m; piv_r[hb] = r; }
    }
    for (int b = 0; b < 32; b++) if ((s_mask >> b) & 1u) {
        uint32_t m = ROW[b]; int r = (int)((s_val >> b) & 1u);
        for (int k = 31; k >= 0; k--) if (((m >> k) & 1u) && is_piv[k]) { m ^= piv_m[k]; r ^= piv_r[k]; }
        if (m == 0u) { if (r) return 0; }
        else { int hb = 31 - __builtin_clz(m); is_piv[hb] = 1; piv_m[hb] = m; piv_r[hb] = r; }
    }
    uint32_t u = 0;
    for (int b = 0; b < 32; b++) {
        if (!is_piv[b]) { if ((rnd >> b) & 1u) u |= (1u << b); }
        else { int val = piv_r[b] ^ __builtin_parity(piv_m[b] & u); if (val) u |= (1u << b); }
    }
    *out_u = u;
    return 1;
}

int r39_run_joint_50state_dp(uint32_t d17, uint32_t rhs1, uint32_t rhs2,
                             const uint8_t s1_opts[32], const uint8_t s2_opts[32],
                             const uint16_t jtbl[32][4], uint8_t out_allow_u[32]) {
    uint64_t fwd[33];
    fwd[0] = 1ULL << (0 * 25 + 2 * 5 + 2);
    for (int b = 0; b < 32; b++) {
        uint64_t cur = fwd[b];
        if (!cur) return 0;
        uint64_t nxt = 0;
        int db = (int)((d17 >> b) & 1u), t1 = (int)((rhs1 >> b) & 1u), t2 = (int)((rhs2 >> b) & 1u);
        uint8_t so1 = s1_opts[b], so2 = s2_opts[b];
        int8_t p1[4][25], p2[4][25]; int np[4] = {0, 0, 0, 0};
        for (int uu = 0; uu < 4; uu++) {
            uint16_t jm = jtbl[b][uu];
            if (!jm) continue;
            uint32_t seen_pair = 0;
            for (int d1i = 0; d1i < 3; d1i++) for (int d2i = 0; d2i < 3; d2i++) {
                if (!((jm >> (d1i * 3 + d2i)) & 1u)) continue;
                int d1 = d1i - 1, d2 = d2i - 1;
                for (int s1i = 0; s1i < 3; s1i++) if ((so1 >> s1i) & 1u) {
                    int v1 = (s1i - 1) + d1;
                    for (int s2i = 0; s2i < 3; s2i++) if ((so2 >> s2i) & 1u) {
                        int v2 = (s2i - 1) + d2;
                        int code = (v1 + 2) * 5 + (v2 + 2);
                        if (!(seen_pair & (1u << code))) {
                            seen_pair |= (1u << code);
                            p1[uu][np[uu]] = (int8_t)v1;
                            p2[uu][np[uu]] = (int8_t)v2;
                            np[uu]++;
                        }
                    }
                }
            }
        }
        uint64_t tmp = cur;
        while (tmp) {
            int st = __builtin_ctzll(tmp); tmp &= tmp - 1ULL;
            int cd = st / 25, rem = st % 25, c1 = rem / 5 - 2, c2 = rem % 5 - 2;
            for (int u0 = 0; u0 < 2; u0++) {
                int su = u0 + db + cd, u1 = su & 1, ncd = su >> 1, uu = (u0 << 1) | u1;
                for (int k = 0; k < np[uu]; k++) {
                    int m1 = c1 + p1[uu][k]; if ((m1 & 1) != t1) continue;
                    int m2 = c2 + p2[uu][k]; if ((m2 & 1) != t2) continue;
                    int nc1 = (b == 31) ? 0 : ((m1 - t1) >> 1);
                    int nc2 = (b == 31) ? 0 : ((m2 - t2) >> 1);
                    if (nc1 >= -2 && nc1 <= 2 && nc2 >= -2 && nc2 <= 2)
                        nxt |= 1ULL << (ncd * 25 + (nc1 + 2) * 5 + (nc2 + 2));
                }
            }
        }
        fwd[b + 1] = nxt;
    }
    if (!fwd[32]) return 0;
    if (out_allow_u) {
        uint64_t bwd = fwd[32];
        for (int b = 31; b >= 0; b--) {
            uint64_t cur = fwd[b], nbwd = 0; uint8_t au = 0;
            int db = (int)((d17 >> b) & 1u), t1 = (int)((rhs1 >> b) & 1u), t2 = (int)((rhs2 >> b) & 1u);
            uint8_t so1 = s1_opts[b], so2 = s2_opts[b];
            int8_t p1[4][25], p2[4][25]; int np[4] = {0, 0, 0, 0};
            for (int uu = 0; uu < 4; uu++) {
                uint16_t jm = jtbl[b][uu]; if (!jm) continue;
                uint32_t seen_pair = 0;
                for (int d1i = 0; d1i < 3; d1i++) for (int d2i = 0; d2i < 3; d2i++) {
                    if (!((jm >> (d1i * 3 + d2i)) & 1u)) continue;
                    int d1 = d1i - 1, d2 = d2i - 1;
                    for (int s1i = 0; s1i < 3; s1i++) if ((so1 >> s1i) & 1u) {
                        int v1 = (s1i - 1) + d1;
                        for (int s2i = 0; s2i < 3; s2i++) if ((so2 >> s2i) & 1u) {
                            int v2 = (s2i - 1) + d2;
                            int code = (v1 + 2) * 5 + (v2 + 2);
                            if (!(seen_pair & (1u << code))) {
                                seen_pair |= (1u << code);
                                p1[uu][np[uu]] = (int8_t)v1; p2[uu][np[uu]] = (int8_t)v2; np[uu]++;
                            }
                        }
                    }
                }
            }
            uint64_t tmp = cur;
            while (tmp) {
                int st = __builtin_ctzll(tmp); tmp &= tmp - 1ULL;
                int cd = st / 25, rem = st % 25, c1 = rem / 5 - 2, c2 = rem % 5 - 2;
                int alive = 0;
                for (int u0 = 0; u0 < 2; u0++) {
                    int su = u0 + db + cd, u1 = su & 1, ncd = su >> 1, uu = (u0 << 1) | u1;
                    for (int k = 0; k < np[uu]; k++) {
                        int m1 = c1 + p1[uu][k]; if ((m1 & 1) != t1) continue;
                        int m2 = c2 + p2[uu][k]; if ((m2 & 1) != t2) continue;
                        int nc1 = (b == 31) ? 0 : ((m1 - t1) >> 1);
                        int nc2 = (b == 31) ? 0 : ((m2 - t2) >> 1);
                        if (nc1 >= -2 && nc1 <= 2 && nc2 >= -2 && nc2 <= 2) {
                            if ((bwd >> (ncd * 25 + (nc1 + 2) * 5 + (nc2 + 2))) & 1ULL) {
                                alive = 1; au |= (uint8_t)(1u << uu); break;
                            }
                        }
                    }
                }
                if (alive) nbwd |= (1ULL << st);
            }
            out_allow_u[b] = au; bwd = nbwd;
        }
    }
    return 1;
}

/* ==================== Concrete Bridge Algebraic Solver ==================== */
#define R39_MAX_V 20480
#define R39_NW    320
#define R39_MAX_G 12288
#define R39_GW    192
#define V_CONST   0xFFFFu

typedef struct { uint16_t v; uint8_t c; } Lit;
typedef struct { Lit b[32]; } W32;
typedef struct { uint16_t a, b, c, o; uint8_t ca, cb, cc, co; } R39Maj;

typedef struct { uint64_t w[R39_NW]; } BV64;
typedef struct { uint64_t w[R39_GW]; } GM64;

typedef struct {
    int nt;
    W32 terms[6];
    int sgns[6];
    uint32_t rhs;
} ConcEq;

#define R39_DEP_W  8
#define R39_MAX_DL 511
#define R39_MAX_NG 2048
#define R39_MAX_X  40960
#define R39_MAX_CEQ 40

typedef struct { uint64_t w[R39_DEP_W]; } DepSet;
typedef struct { uint16_t v[256]; uint8_t bad[256]; uint16_t nl; } R39Nogood;
typedef struct { uint16_t v[4]; uint8_t nv, rhs; } R39Xor;

static inline DepSet dep_zero(void) { DepSet d; memset(&d, 0, sizeof(d)); return d; }
static inline void dep_or(DepSet *dst, DepSet src) {
    for (int i = 0; i < R39_DEP_W; i++) dst->w[i] |= src.w[i];
}

typedef struct {
    int n_vars;
    BV64 piv_m[R39_MAX_V];
    uint64_t piv_has[R39_NW];
    uint8_t piv_r[R39_MAX_V];
    DepSet piv_dep[R39_MAX_V];
    int n_piv;
    uint16_t trail[R39_MAX_V];
    int trail_len;
    int8_t val[R39_MAX_V];
    DepSet val_dep[R39_MAX_V];
    uint16_t val_trail[R39_MAX_V];
    int val_trail_len;
    int root_rec;

    R39Maj maj[R39_MAX_G];
    int n_maj;
    R39Xor xors[R39_MAX_X];
    int n_xors, built;
    uint32_t xor_off[R39_MAX_V + 1], maj_off[R39_MAX_V + 1];
    uint16_t xor_adj[R39_MAX_X * 4], maj_adj[R39_MAX_G * 4];
    int dyn_xor;

    int n_prim;
    uint16_t prim_order[R39_MAX_V];
    int n_prim_ord;
    uint64_t ht_key[65536];
    uint16_t ht_val[65536];

    /* Bookkeeping of semantic words for concrete multi-term carry DP & extraction */
    W32 A0[26], A1[26], E0[26], E1[26], W0[22], W1[22];
    ConcEq conc_eqs[R39_MAX_CEQ];
    int n_conc_eqs;

    /* Extra CNF clauses (e.g., Sinz sequential-counter cardinality bounds) */
    uint32_t *ecl;
    uint32_t ecl_sz, ecl_cap;

    const R39Spec *sp;
    uint32_t inc_w_mask;
    int is_pinl_freer;
    R39PinLOpts pinl_opt;
    R39Witness *out_wit;
    int solved;
    R39Status status;
    R39Status error_status;
    uint64_t nodes, leaves, concsum_prunes, la_forces, node_cap;
    double deadline;
} R39Solver;

const char *r39_status_name(R39Status s) {
    switch (s) {
    case R39_STATUS_SAT:                 return "SAT";
    case R39_STATUS_UNSAT_CONSTRUCTION:  return "UNSAT_CONSTRUCTION";
    case R39_STATUS_UNSAT_ROOT:          return "UNSAT_ROOT";
    case R39_STATUS_UNSAT_CDCL:          return "UNSAT_CDCL";
    case R39_STATUS_NODE_LIMIT:          return "NODE_LIMIT";
    case R39_STATUS_TIME_LIMIT:          return "TIME_LIMIT";
    case R39_STATUS_ALLOC_ERROR:         return "ALLOC_ERROR";
    case R39_STATUS_ENCODING_ERROR:      return "ENCODING_ERROR";
    case R39_STATUS_MODEL_CHECK_FAILED:  return "MODEL_CHECK_FAILED";
    default:                             return "UNKNOWN";
    }
}

static inline int has_piv(const R39Solver *S, uint16_t v) {
    return (int)((S->piv_has[v >> 6] >> (v & 63)) & 1ULL);
}
static inline Lit lit_const(uint8_t c) { return (Lit){ V_CONST, (uint8_t)(c & 1u) }; }
static inline Lit lit_not(Lit l) { return (Lit){ l.v, (uint8_t)(l.c ^ 1u) }; }
static inline int lit_same(Lit x, Lit y) { return x.v == y.v && x.c == y.c; }
static inline int lit_opp(Lit x, Lit y)  { return x.v == y.v && x.c == (y.c ^ 1u); }

static inline int val_fast(const R39Solver *S, Lit l) {
    if (l.v == V_CONST) return (int)(l.c & 1u);
    int8_t v = S->val[l.v];
    return (v < 0) ? -1 : (int)(v ^ l.c);
}

static inline int gf2_eval_lit_dep(R39Solver *S, Lit l, DepSet *out_d) {
    if (l.v == V_CONST) { if (out_d) *out_d = dep_zero(); return (int)(l.c & 1u); }
    if (S->val[l.v] >= 0) { if (out_d) *out_d = S->val_dep[l.v]; return (int)(S->val[l.v] ^ l.c); }
    if (!has_piv(S, l.v)) return -1;
    BV64 m;
    int lw = l.v >> 6;
    memset(m.w, 0, (size_t)(lw + 1) * sizeof(uint64_t));
    m.w[lw] = 1ULL << (l.v & 63);
    uint8_t c = l.c;
    DepSet d = dep_zero();
    for (int wi = l.v >> 6; wi >= 0; wi--) {
        uint64_t cur = m.w[wi];
        while (cur) {
            int bit = 63 - __builtin_clzll(cur);
            int b = (wi << 6) + bit;
            if (S->val[b] >= 0) {
                c ^= (uint8_t)S->val[b]; dep_or(&d, S->val_dep[b]);
                m.w[wi] ^= (1ULL << bit); cur = m.w[wi]; continue;
            }
            if (!has_piv(S, (uint16_t)b)) return -1;
            uint8_t r = S->piv_r[b];
            dep_or(&d, S->piv_dep[b]);
            const uint64_t *pm = S->piv_m[b].w;
            for (int k = 0; k <= wi; k++) m.w[k] ^= pm[k];
            c ^= r;
            cur = m.w[wi];
        }
    }
    if (S->val[l.v] < 0) {
        S->val[l.v] = (int8_t)((c ^ l.c) & 1u);
        S->val_dep[l.v] = d;
        S->val_trail[S->val_trail_len++] = l.v;
    }
    if (out_d) *out_d = d;
    return (int)(c & 1u);
}

static inline int gf2_eval_xor2_dep(R39Solver *S, Lit a, Lit b, DepSet *out_d) {
    if (a.v == b.v) { if (out_d) *out_d = dep_zero(); return (int)((a.c ^ b.c) & 1u); }
    int fa = val_fast(S, a), fb = val_fast(S, b);
    if (fa >= 0 && fb >= 0) {
        if (out_d) {
            DepSet d = (a.v == V_CONST) ? dep_zero() : S->val_dep[a.v];
            if (b.v != V_CONST) dep_or(&d, S->val_dep[b.v]);
            *out_d = d;
        }
        return fa ^ fb;
    }
    if (fa >= 0) {
        DepSet db; int eb = gf2_eval_lit_dep(S, b, &db);
        if (eb < 0) return -1;
        if (out_d) { if (a.v != V_CONST) dep_or(&db, S->val_dep[a.v]); *out_d = db; }
        return fa ^ eb;
    }
    if (fb >= 0) {
        DepSet da; int ea = gf2_eval_lit_dep(S, a, &da);
        if (ea < 0) return -1;
        if (out_d) { if (b.v != V_CONST) dep_or(&da, S->val_dep[b.v]); *out_d = da; }
        return fb ^ ea;
    }
    if (!has_piv(S, a.v) && !has_piv(S, b.v)) return -1;
    if (a.v > b.v) { if (!has_piv(S, a.v)) return -1; }
    else { if (!has_piv(S, b.v)) return -1; }
    BV64 m;
    int top_w = (int)((a.v > b.v ? a.v : b.v) >> 6);
    memset(m.w, 0, (size_t)(top_w + 1) * sizeof(uint64_t));
    m.w[a.v >> 6] ^= 1ULL << (a.v & 63);
    m.w[b.v >> 6] ^= 1ULL << (b.v & 63);
    uint8_t c = a.c ^ b.c;
    DepSet d = dep_zero();
    for (int wi = top_w; wi >= 0; wi--) {
        uint64_t cur = m.w[wi];
        while (cur) {
            int bit = 63 - __builtin_clzll(cur);
            int p = (wi << 6) + bit;
            if (S->val[p] >= 0) {
                c ^= (uint8_t)S->val[p]; dep_or(&d, S->val_dep[p]);
                m.w[wi] ^= (1ULL << bit); cur = m.w[wi]; continue;
            }
            if (!has_piv(S, (uint16_t)p)) return -1;
            c ^= S->piv_r[p]; dep_or(&d, S->piv_dep[p]);
            const uint64_t *pm = S->piv_m[p].w;
            for (int k = 0; k <= wi; k++) m.w[k] ^= pm[k];
            cur = m.w[wi];
        }
    }
    if (out_d) *out_d = d;
    return (int)(c & 1u);
}

static int gf2_add_bv_dep(R39Solver *S, BV64 *m, uint8_t rhs, int top_w,
                          DepSet in_dep, DepSet *out_conf, int *na) {
    rhs &= 1u;
    DepSet d = in_dep;
    for (int wi = top_w; wi >= 0; wi--) {
        uint64_t cur = m->w[wi];
        while (cur) {
            int bit = 63 - __builtin_clzll(cur);
            int p = (wi << 6) + bit;
            if (S->val[p] >= 0) {
                rhs ^= (uint8_t)S->val[p];
                dep_or(&d, S->val_dep[p]);
                m->w[wi] ^= (1ULL << bit);
                cur = m->w[wi];
                continue;
            }
            if (has_piv(S, (uint16_t)p)) {
                rhs ^= S->piv_r[p];
                dep_or(&d, S->piv_dep[p]);
                const uint64_t *pm = S->piv_m[p].w;
                for (int k = 0; k <= wi; k++) m->w[k] ^= pm[k];
                cur = m->w[wi];
            } else {
                S->piv_m[p] = *m;
                S->piv_r[p] = rhs;
                S->piv_dep[p] = d;
                S->piv_has[wi] |= 1ULL << bit;
                S->n_piv++;
                S->trail[S->trail_len++] = (uint16_t)p;
                if (na) (*na)++;
                int pop = __builtin_popcountll(m->w[wi]);
                if (pop == 1) {
                    int lone = 1;
                    for (int k = 0; k < wi; k++) if (m->w[k]) { lone = 0; break; }
                    if (lone && S->val[p] < 0) {
                        S->val[p] = (int8_t)rhs;
                        S->val_dep[p] = d;
                        S->val_trail[S->val_trail_len++] = (uint16_t)p;
                    }
                }
                return 1;
            }
        }
    }
    if (rhs == 0u) return 1;
    if (out_conf) *out_conf = d;
    return 0;
}

static inline int gf2_add_xor2_dep(R39Solver *S, Lit a, Lit b, uint8_t eq_rhs,
                                   DepSet in_dep, DepSet *out_conf) {
    uint8_t r = eq_rhs ^ a.c ^ b.c;
    if (a.v == b.v) {
        if (r == 0u) return 1;
        if (out_conf) *out_conf = in_dep;
        return 0;
    }
    BV64 m;
    int top_w = 0;
    if (a.v != V_CONST && (a.v >> 6) > top_w) top_w = a.v >> 6;
    if (b.v != V_CONST && (b.v >> 6) > top_w) top_w = b.v >> 6;
    memset(m.w, 0, (size_t)(top_w + 1) * sizeof(uint64_t));
    if (a.v != V_CONST) m.w[a.v >> 6] ^= 1ULL << (a.v & 63);
    if (b.v != V_CONST) m.w[b.v >> 6] ^= 1ULL << (b.v & 63);
    return gf2_add_bv_dep(S, &m, r, top_w, in_dep, out_conf, NULL);
}

static inline int gf2_add_eq_lits_dep(R39Solver *S, int nl, const Lit *ls, uint8_t rhs,
                                      DepSet in_dep, DepSet *out_conf) {
    BV64 m;
    int top_w = 0;
    for (int i = 0; i < nl; i++) if (ls[i].v != V_CONST && (ls[i].v >> 6) > top_w) top_w = ls[i].v >> 6;
    memset(m.w, 0, (size_t)(top_w + 1) * sizeof(uint64_t));
    for (int i = 0; i < nl; i++) {
        rhs ^= ls[i].c;
        if (ls[i].v != V_CONST) m.w[ls[i].v >> 6] ^= 1ULL << (ls[i].v & 63);
    }
    return gf2_add_bv_dep(S, &m, rhs, top_w, in_dep, out_conf, NULL);
}

static int record_xor_clause(R39Solver *S, int nl, const Lit *ls, uint8_t rhs, int force) {
    if (!force && S->built) return 1;
    if (S->n_xors >= R39_MAX_X) {
        if (S->error_status == R39_STATUS_UNKNOWN) S->error_status = R39_STATUS_ENCODING_ERROR;
        return 0;
    }
    R39Xor x; memset(&x, 0, sizeof(x));
    x.rhs = rhs & 1u;
    for (int i = 0; i < nl; i++) {
        x.rhs ^= ls[i].c;
        if (ls[i].v != V_CONST) {
            int found = -1;
            for (int k = 0; k < x.nv; k++) if (x.v[k] == ls[i].v) { found = k; break; }
            if (found >= 0) x.v[found] = x.v[--x.nv];
            else if (x.nv < 4) x.v[x.nv++] = ls[i].v;
            else {
                if (S->error_status == R39_STATUS_UNKNOWN) S->error_status = R39_STATUS_ENCODING_ERROR;
                return 0;
            }
        }
    }
    if (x.nv >= 1) S->xors[S->n_xors++] = x;
    return 1;
}

static inline int gf2_add_xor2(R39Solver *S, Lit a, Lit b, uint8_t eq_rhs, uint16_t *ad, int *na) {
    (void)ad; (void)na;
    Lit ls[2] = { a, b };
    if (!record_xor_clause(S, 2, ls, eq_rhs, 0)) return 0;
    return gf2_add_xor2_dep(S, a, b, eq_rhs, dep_zero(), NULL);
}

static inline int gf2_add_eq_lits(R39Solver *S, int nl, const Lit *ls, uint8_t rhs, uint16_t *ad, int *na) {
    (void)ad; (void)na;
    if (nl <= 4 && !record_xor_clause(S, nl, ls, rhs, 0)) return 0;
    return gf2_add_eq_lits_dep(S, nl, ls, rhs, dep_zero(), NULL);
}

static int alloc_var(R39Solver *S, Lit *out) {
    if (S->n_vars >= R39_MAX_V) {
        if (S->error_status == R39_STATUS_UNKNOWN) S->error_status = R39_STATUS_ENCODING_ERROR;
        return 0;
    }
    *out = (Lit){ (uint16_t)(S->n_vars++), 0 };
    return 1;
}

static void w32_const(W32 *W, uint32_t v) {
    for (int b = 0; b < 32; b++) W->b[b] = lit_const((uint8_t)((v >> b) & 1u));
}
static int w32_alloc(R39Solver *S, W32 *W) {
    for (int b = 0; b < 32; b++) if (!alloc_var(S, &W->b[b])) return 0;
    return 1;
}

static inline uint64_t ht_hash64(uint64_t k) {
    k ^= k >> 30; k *= 0xbf58476d1ce4e5b9ULL;
    k ^= k >> 27; k *= 0x94d049bb133111ebULL;
    return k ^ (k >> 31);
}

static int ht_lookup(const R39Solver *S, uint64_t key, uint16_t *out_v) {
    uint32_t idx = (uint32_t)ht_hash64(key) & 65535u;
    for (int step = 0; step < 32; step++) {
        uint64_t k = S->ht_key[idx];
        if (k == 0ULL) return 0;
        if (k == key) { *out_v = S->ht_val[idx]; return 1; }
        idx = (idx + 1u) & 65535u;
    }
    return 0;
}

static void ht_insert(R39Solver *S, uint64_t key, uint16_t v) {
    uint32_t idx = (uint32_t)ht_hash64(key) & 65535u;
    for (int step = 0; step < 32; step++) {
        if (S->ht_key[idx] == 0ULL || S->ht_key[idx] == key) {
            S->ht_key[idx] = key; S->ht_val[idx] = v; return;
        }
        idx = (idx + 1u) & 65535u;
    }
}

static int add_xor2_lit(R39Solver *S, Lit a, Lit b, Lit *out, uint16_t *ad, int *na) {
    if (a.v == V_CONST) { *out = a.c ? lit_not(b) : b; return 1; }
    if (b.v == V_CONST) { *out = b.c ? lit_not(a) : a; return 1; }
    if (lit_same(a, b)) { *out = lit_const(0); return 1; }
    if (lit_opp(a, b))  { *out = lit_const(1); return 1; }
    uint16_t v0 = a.v < b.v ? a.v : b.v, v1 = a.v < b.v ? b.v : a.v;
    uint8_t flip = (uint8_t)(a.c ^ b.c);
    uint64_t key = ((uint64_t)1 << 48) | ((uint64_t)v0 << 16) | (uint64_t)v1;
    uint16_t hv = 0;
    if (ht_lookup(S, key, &hv)) { *out = (Lit){ hv, flip }; return 1; }
    if (!alloc_var(S, out)) return 0;
    ht_insert(S, key, out->v);
    out->c = flip;
    Lit ls[3] = { (Lit){v0, 0}, (Lit){v1, 0}, (Lit){out->v, 0} };
    return gf2_add_eq_lits(S, 3, ls, 0u, ad, na);
}

static int add_xor3_lit(R39Solver *S, Lit a, Lit b, Lit c, Lit *out, uint16_t *ad, int *na) {
    if (a.v == V_CONST) return add_xor2_lit(S, b, a.c ? lit_not(c) : c, out, ad, na);
    if (b.v == V_CONST) return add_xor2_lit(S, a, b.c ? lit_not(c) : c, out, ad, na);
    if (c.v == V_CONST) return add_xor2_lit(S, a, c.c ? lit_not(b) : b, out, ad, na);
    if (lit_same(a, b)) { *out = c; return 1; }
    if (lit_opp(a, b))  { *out = lit_not(c); return 1; }
    if (lit_same(a, c)) { *out = b; return 1; }
    if (lit_opp(a, c))  { *out = lit_not(b); return 1; }
    if (lit_same(b, c)) { *out = a; return 1; }
    if (lit_opp(b, c))  { *out = lit_not(a); return 1; }
    uint16_t vs[3] = { a.v, b.v, c.v };
    if (vs[0] > vs[1]) { uint16_t t=vs[0]; vs[0]=vs[1]; vs[1]=t; }
    if (vs[1] > vs[2]) { uint16_t t=vs[1]; vs[1]=vs[2]; vs[2]=t; }
    if (vs[0] > vs[1]) { uint16_t t=vs[0]; vs[0]=vs[1]; vs[1]=t; }
    uint8_t flip = (uint8_t)(a.c ^ b.c ^ c.c);
    uint64_t key = ((uint64_t)2 << 48) | ((uint64_t)vs[0] << 32) | ((uint64_t)vs[1] << 16) | (uint64_t)vs[2];
    uint16_t hv = 0;
    if (ht_lookup(S, key, &hv)) { *out = (Lit){ hv, flip }; return 1; }
    if (!alloc_var(S, out)) return 0;
    ht_insert(S, key, out->v);
    out->c = flip;
    Lit ls[4] = { (Lit){vs[0],0}, (Lit){vs[1],0}, (Lit){vs[2],0}, (Lit){out->v,0} };
    return gf2_add_eq_lits(S, 4, ls, 0u, ad, na);
}

static int add_maj_lit(R39Solver *S, Lit a, Lit b, Lit c, Lit *out, uint16_t *ad, int *na) {
    (void)ad; (void)na;
    if (lit_same(a, b)) { *out = a; return 1; }
    if (lit_same(a, c)) { *out = a; return 1; }
    if (lit_same(b, c)) { *out = b; return 1; }
    if (lit_opp(a, b))  { *out = c; return 1; }
    if (lit_opp(a, c))  { *out = b; return 1; }
    if (lit_opp(b, c))  { *out = a; return 1; }
    uint32_t ps[3] = {
        (a.v == V_CONST) ? (0x10000u | a.c) : (((uint32_t)a.v << 1) | a.c),
        (b.v == V_CONST) ? (0x10000u | b.c) : (((uint32_t)b.v << 1) | b.c),
        (c.v == V_CONST) ? (0x10000u | c.c) : (((uint32_t)c.v << 1) | c.c)
    };
    if (ps[0] > ps[1]) { uint32_t t=ps[0]; ps[0]=ps[1]; ps[1]=t; }
    if (ps[1] > ps[2]) { uint32_t t=ps[1]; ps[1]=ps[2]; ps[2]=t; }
    if (ps[0] > ps[1]) { uint32_t t=ps[0]; ps[0]=ps[1]; ps[1]=t; }
    uint64_t key = ((uint64_t)3 << 51) | ((uint64_t)ps[0] << 34) | ((uint64_t)ps[1] << 17) | (uint64_t)ps[2];
    uint16_t hv = 0;
    if (ht_lookup(S, key, &hv)) { *out = (Lit){ hv, 0 }; return 1; }
    if (!alloc_var(S, out)) return 0;
    if (S->n_maj >= R39_MAX_G) {
        if (S->error_status == R39_STATUS_UNKNOWN) S->error_status = R39_STATUS_ENCODING_ERROR;
        return 0;
    }
    ht_insert(S, key, out->v);
    S->maj[S->n_maj++] = (R39Maj){ a.v, b.v, c.v, out->v, a.c, b.c, c.c, out->c };
    return 1;
}

static int add_ch_lit(R39Solver *S, Lit e, Lit f, Lit g, Lit *out, uint16_t *ad, int *na) {
    if (e.v == V_CONST) { *out = e.c ? f : g; return 1; }
    if (lit_same(f, g)) { *out = f; return 1; }
    /* CH(e, f, g) = g ^ (e & (f ^ g)), where (x & y) = MAJ(x, y, ZERO)! */
    Lit df; if (!add_xor2_lit(S, f, g, &df, ad, na)) return 0;
    Lit and_efg; if (!add_maj_lit(S, e, df, lit_const(0), &and_efg, ad, na)) return 0;
    return add_xor2_lit(S, g, and_efg, out, ad, na);
}

static int w32_S0(R39Solver *S, const W32 *A, W32 *O, uint16_t *ad, int *na) {
    for (int b=0;b<32;b++) if (!add_xor3_lit(S,A->b[(b+2)&31],A->b[(b+13)&31],A->b[(b+22)&31],&O->b[b],ad,na)) return 0; return 1;
}
static int w32_S1(R39Solver *S, const W32 *E, W32 *O, uint16_t *ad, int *na) {
    for (int b=0;b<32;b++) if (!add_xor3_lit(S,E->b[(b+6)&31],E->b[(b+11)&31],E->b[(b+25)&31],&O->b[b],ad,na)) return 0; return 1;
}
static int w32_s0(R39Solver *S, const W32 *W, W32 *O, uint16_t *ad, int *na) {
    for (int b=0;b<32;b++) {
        Lit c3 = (b + 3 < 32) ? W->b[b + 3] : lit_const(0);
        if (!add_xor3_lit(S, W->b[(b+7)&31], W->b[(b+18)&31], c3, &O->b[b], ad, na)) return 0;
    }
    return 1;
}
static int w32_s1(R39Solver *S, const W32 *W, W32 *O, uint16_t *ad, int *na) {
    for (int b=0;b<32;b++) {
        Lit c10 = (b + 10 < 32) ? W->b[b + 10] : lit_const(0);
        if (!add_xor3_lit(S, W->b[(b+17)&31], W->b[(b+19)&31], c10, &O->b[b], ad, na)) return 0;
    }
    return 1;
}
static int w32_MAJ(R39Solver *S, const W32 *A, const W32 *B, const W32 *C, W32 *O, uint16_t *ad, int *na) {
    for (int b=0;b<32;b++) if (!add_maj_lit(S,A->b[b],B->b[b],C->b[b],&O->b[b],ad,na)) return 0; return 1;
}
static int w32_CH(R39Solver *S, const W32 *E, const W32 *F, const W32 *G, W32 *O, uint16_t *ad, int *na) {
    for (int b=0;b<32;b++) if (!add_ch_lit(S,E->b[b],F->b[b],G->b[b],&O->b[b],ad,na)) return 0; return 1;
}

static int w32_add2(R39Solver *S, const W32 *A, const W32 *B, int c0, W32 *Z, uint16_t *ad, int *na) {
    Lit c = lit_const((uint8_t)(c0 & 1));
    for (int b = 0; b < 32; b++) {
        if (!add_xor3_lit(S, A->b[b], B->b[b], c, &Z->b[b], ad, na)) return 0;
        if (b < 31) { Lit nc; if (!add_maj_lit(S, A->b[b], B->b[b], c, &nc, ad, na)) return 0; c = nc; }
    }
    return 1;
}

static int w32_csa(R39Solver *S, const W32 *A, const W32 *B, const W32 *C, int c0, W32 *Sum, W32 *Csh, uint16_t *ad, int *na) {
    Csh->b[0] = lit_const((uint8_t)(c0 & 1));
    for (int b = 0; b < 32; b++) {
        if (!add_xor3_lit(S, A->b[b], B->b[b], C->b[b], &Sum->b[b], ad, na)) return 0;
        if (b < 31) { if (!add_maj_lit(S, A->b[b], B->b[b], C->b[b], &Csh->b[b+1], ad, na)) return 0; }
    }
    return 1;
}

static int w32_eq(R39Solver *S, const W32 *A, const W32 *B, uint16_t *ad, int *na) {
    for (int b = 0; b < 32; b++) if (!gf2_add_xor2(S, A->b[b], B->b[b], 0u, ad, na)) return 0;
    return 1;
}

static int w32_add_many(R39Solver *S, int nt, const W32 *terms[], W32 *Out, uint16_t *ad, int *na) {
    W32 cur = *terms[0];
    if (nt == 1) { *Out = cur; return 1; }
    if (nt == 2) return w32_add2(S, &cur, terms[1], 0, Out, ad, na);
    W32 s = cur, c;
    int i = 1;
    while (i + 1 < nt) {
        W32 ns;
        if (!w32_csa(S, &s, terms[i], terms[i+1], 0, &ns, &c, ad, na)) return 0;
        if (!w32_add2(S, &ns, &c, 0, &s, ad, na)) return 0;
        i += 2;
    }
    if (i < nt) { if (!w32_add2(S, &s, terms[i], 0, Out, ad, na)) return 0; }
    else *Out = s;
    return 1;
}

/* Emit signed-difference equation: sum_pos(P1 - P0) - sum_neg(N1 - N0) == d_mod (mod 2^32).
 * Cancels identical bit pairs automatically (zero carries on matching bits)! */
static int emit_diff_eq(R39Solver *S, int np, const W32 *pos0[], const W32 *pos1[],
                        int nn, const W32 *neg0[], const W32 *neg1[], uint32_t d_mod,
                        uint16_t *ad, int *na) {
    Lit c_pool[12];
    int nc = 0;
    uint32_t rhs_target = d_mod;
    for (int b = 0; b < 32; b++) {
        uint32_t nact = 0;
        for (int i = 0; i < np; i++) if (!lit_same(pos0[i]->b[b], pos1[i]->b[b])) nact++;
        for (int i = 0; i < nn; i++) if (!lit_same(neg0[i]->b[b], neg1[i]->b[b])) nact++;
        rhs_target += (nact << b);
    }
    nc = 0;
    for (int b = 0; b < 32; b++) {
        Lit bits[28]; int nb = 0;
        for (int i = 0; i < nc; i++) bits[nb++] = c_pool[i];
        for (int i = 0; i < np; i++) {
            Lit p0 = pos0[i]->b[b], p1 = pos1[i]->b[b];
            if (lit_same(p0, p1)) continue;
            bits[nb++] = p1; bits[nb++] = lit_not(p0);
        }
        for (int i = 0; i < nn; i++) {
            Lit n0 = neg0[i]->b[b], n1 = neg1[i]->b[b];
            if (lit_same(n0, n1)) continue;
            bits[nb++] = n0; bits[nb++] = lit_not(n1);
        }
        /* CSA-reduce `bits[0..nb-1]` down to 1 parity bit (equal to rhs_bit) + carries for b+1! */
        uint8_t tb = (uint8_t)((rhs_target >> b) & 1u);
        int next_nc = 0; Lit next_c[12];
        while (nb >= 3) {
            Lit sum_l, car_l;
            if (!add_xor3_lit(S, bits[0], bits[1], bits[2], &sum_l, ad, na)) return 0;
            if (b < 31) {
                if (!add_maj_lit(S, bits[0], bits[1], bits[2], &car_l, ad, na)) return 0;
                if (next_nc < 12) next_c[next_nc++] = car_l;
            }
            for (int k = 3; k < nb; k++) bits[k - 2] = bits[k];
            bits[0] = sum_l; nb -= 2;
        }
        if (nb == 2) {
            if (b < 31) {
                Lit car_l;
                if (!add_maj_lit(S, bits[0], bits[1], lit_const(0), &car_l, ad, na)) return 0;
                if (next_nc < 12) next_c[next_nc++] = car_l;
            }
            if (!gf2_add_xor2(S, bits[0], bits[1], tb, ad, na)) return 0;
        } else if (nb == 1) {
            if (!gf2_add_eq_lits(S, 1, bits, tb, ad, na)) return 0;
        } else {
            if (tb != 0u) return 0;
        }
        nc = next_nc;
        for (int i = 0; i < nc; i++) c_pool[i] = next_c[i];
    }
    return 1;
}

static int pin_signed_word(R39Solver *S, uint32_t xmask, uint32_t dmod, W32 *W0, W32 *W1, uint16_t *ad, int *na) {
    if (xmask == 0u && dmod == 0u) {
        if (!w32_alloc(S, W0)) return 0;
        *W1 = *W0;
        return 1;
    }
    uint32_t wm = 0, wv = 0;
    if (solve_signed_bits(xmask, dmod, &wm, &wv)) {
        for (int b = 0; b < 32; b++) {
            if ((xmask >> b) & 1u) {
                if ((wm >> b) & 1u) {
                    uint8_t bit0 = (uint8_t)((wv >> b) & 1u);
                    W0->b[b] = lit_const(bit0); W1->b[b] = lit_const(bit0 ^ 1u);
                } else {
                    if (!alloc_var(S, &W0->b[b])) return 0;
                    W1->b[b] = lit_not(W0->b[b]);
                }
            } else {
                if (!alloc_var(S, &W0->b[b])) return 0;
                W1->b[b] = W0->b[b];
            }
        }
        return 1;
    }
    if (!w32_alloc(S, W0)) return 0;
    for (int b = 0; b < 32; b++) {
        if ((xmask >> b) & 1u) { if (!alloc_var(S, &W1->b[b])) return 0; }
        else W1->b[b] = W0->b[b];
    }
    const W32 *p0[1] = { W0 }, *p1[1] = { W1 };
    return emit_diff_eq(S, 1, p0, p1, 0, NULL, NULL, dmod, ad, na);
}

static void add_conc_eq(R39Solver *S, int nt, const W32 terms[], const int sgns[], uint32_t rhs) {
    if (S->n_conc_eqs >= R39_MAX_CEQ) return;
    ConcEq *ce = &S->conc_eqs[S->n_conc_eqs++];
    ce->nt = nt; ce->rhs = rhs;
    for (int i = 0; i < nt; i++) { ce->terms[i] = terms[i]; ce->sgns[i] = sgns[i]; }
}

static inline DepSet dep_pair(const R39Solver *S, Lit a, Lit b) {
    DepSet d = (a.v == V_CONST) ? dep_zero() : S->val_dep[a.v];
    if (b.v != V_CONST) dep_or(&d, S->val_dep[b.v]);
    return d;
}

static int build_csr(R39Solver *S) {
    int nv = S->n_vars;
    memset(S->xor_off, 0, (size_t)(nv + 1) * sizeof(uint32_t));
    for (int i = 0; i < S->n_xors; i++) {
        if (S->xors[i].nv < 2) continue;
        for (int k = 0; k < S->xors[i].nv; k++) S->xor_off[S->xors[i].v[k] + 1]++;
    }
    for (int v = 0; v < nv; v++) S->xor_off[v + 1] += S->xor_off[v];
    uint32_t *cur = (uint32_t *)malloc((size_t)(nv + 1) * sizeof(uint32_t));
    if (!cur) {
        if (S->error_status == R39_STATUS_UNKNOWN) S->error_status = R39_STATUS_ALLOC_ERROR;
        return 0;
    }
    memcpy(cur, S->xor_off, (size_t)(nv + 1) * sizeof(uint32_t));
    for (int i = 0; i < S->n_xors; i++) {
        if (S->xors[i].nv < 2) continue;
        for (int k = 0; k < S->xors[i].nv; k++) S->xor_adj[cur[S->xors[i].v[k]]++] = (uint16_t)i;
    }

    memset(S->maj_off, 0, (size_t)(nv + 1) * sizeof(uint32_t));
    for (int i = 0; i < S->n_maj; i++) {
        const R39Maj *g = &S->maj[i];
        uint16_t vs[4] = { g->a, g->b, g->c, g->o };
        for (int k = 0; k < 4; k++) if (vs[k] < nv) {
            int dup = 0; for (int j = 0; j < k; j++) if (vs[j] == vs[k]) dup = 1;
            if (!dup) S->maj_off[vs[k] + 1]++;
        }
    }
    for (int v = 0; v < nv; v++) S->maj_off[v + 1] += S->maj_off[v];
    memcpy(cur, S->maj_off, (size_t)(nv + 1) * sizeof(uint32_t));
    for (int i = 0; i < S->n_maj; i++) {
        const R39Maj *g = &S->maj[i];
        uint16_t vs[4] = { g->a, g->b, g->c, g->o };
        for (int k = 0; k < 4; k++) if (vs[k] < nv) {
            int dup = 0; for (int j = 0; j < k; j++) if (vs[j] == vs[k]) dup = 1;
            if (!dup) S->maj_adj[cur[vs[k]]++] = (uint16_t)i;
        }
    }
    free(cur);
    S->built = 1;
    return 1;
}

static int check_maj_gate_fast(R39Solver *S, GM64 *act, int idx, int need_xor2, int *ch_p, int *ch_x2, DepSet *out_conf) {
    const R39Maj *g = &S->maj[idx];
    Lit la = {g->a, g->ca}, lb = {g->b, g->cb}, lc = {g->c, g->cc}, lo = {g->o, g->co};
    int va = val_fast(S, la), vb = val_fast(S, lb), vc = val_fast(S, lc), vo = val_fast(S, lo);
    if (!need_xor2 && va < 0 && vb < 0 && vc < 0 && vo < 0) return 1;
    int bef = S->trail_len, vbef = S->val_trail_len;
    DepSet d;
    #define REC_X2(L1, L2) do { if (S->root_rec) { Lit _ls[2] = {(L1), (L2)}; if (!record_xor_clause(S, 2, _ls, 0u, 1)) return 0; } } while (0)
    int eab = (va >= 0 && vb >= 0) ? (d = dep_pair(S, la, lb), va ^ vb) : (need_xor2 ? gf2_eval_xor2_dep(S, la, lb, &d) : -1);
    if (eab == 0) { if (!gf2_add_xor2_dep(S, lo, la, 0u, d, out_conf)) return 0; REC_X2(lo, la); if (S->trail_len > bef || S->val_trail_len > vbef) { *ch_p = 1; if (va < 0 && vo < 0) *ch_x2 = 1; } act->w[idx>>6] &= ~(1ULL<<(idx&63)); return 1; }
    if (eab == 1) { if (!gf2_add_xor2_dep(S, lo, lc, 0u, d, out_conf)) return 0; REC_X2(lo, lc); if (S->trail_len > bef || S->val_trail_len > vbef) { *ch_p = 1; if (vc < 0 && vo < 0) *ch_x2 = 1; } act->w[idx>>6] &= ~(1ULL<<(idx&63)); return 1; }
    int eac = (va >= 0 && vc >= 0) ? (d = dep_pair(S, la, lc), va ^ vc) : (need_xor2 ? gf2_eval_xor2_dep(S, la, lc, &d) : -1);
    if (eac == 0) { if (!gf2_add_xor2_dep(S, lo, la, 0u, d, out_conf)) return 0; REC_X2(lo, la); if (S->trail_len > bef || S->val_trail_len > vbef) { *ch_p = 1; if (va < 0 && vo < 0) *ch_x2 = 1; } act->w[idx>>6] &= ~(1ULL<<(idx&63)); return 1; }
    if (eac == 1) { if (!gf2_add_xor2_dep(S, lo, lb, 0u, d, out_conf)) return 0; REC_X2(lo, lb); if (S->trail_len > bef || S->val_trail_len > vbef) { *ch_p = 1; if (vb < 0 && vo < 0) *ch_x2 = 1; } act->w[idx>>6] &= ~(1ULL<<(idx&63)); return 1; }
    int ebc = (vb >= 0 && vc >= 0) ? (d = dep_pair(S, lb, lc), vb ^ vc) : (need_xor2 ? gf2_eval_xor2_dep(S, lb, lc, &d) : -1);
    if (ebc == 0) { if (!gf2_add_xor2_dep(S, lo, lb, 0u, d, out_conf)) return 0; REC_X2(lo, lb); if (S->trail_len > bef || S->val_trail_len > vbef) { *ch_p = 1; if (vb < 0 && vo < 0) *ch_x2 = 1; } act->w[idx>>6] &= ~(1ULL<<(idx&63)); return 1; }
    if (ebc == 1) { if (!gf2_add_xor2_dep(S, lo, la, 0u, d, out_conf)) return 0; REC_X2(lo, la); if (S->trail_len > bef || S->val_trail_len > vbef) { *ch_p = 1; if (va < 0 && vo < 0) *ch_x2 = 1; } act->w[idx>>6] &= ~(1ULL<<(idx&63)); return 1; }
    int eoc = (vo >= 0 && vc >= 0) ? (d = dep_pair(S, lo, lc), vo ^ vc) : (need_xor2 ? gf2_eval_xor2_dep(S, lo, lc, &d) : -1);
    if (eoc == 1) {
        if (!gf2_add_xor2_dep(S, la, lo, 0u, d, out_conf)) return 0;
        if (!gf2_add_xor2_dep(S, lb, lo, 0u, d, out_conf)) return 0;
        REC_X2(la, lo); REC_X2(lb, lo);
        if (S->trail_len > bef || S->val_trail_len > vbef) *ch_p = 1;
        act->w[idx>>6] &= ~(1ULL<<(idx&63)); return 1;
    }
    int eoa = (vo >= 0 && va >= 0) ? (d = dep_pair(S, lo, la), vo ^ va) : (need_xor2 ? gf2_eval_xor2_dep(S, lo, la, &d) : -1);
    if (eoa == 1) {
        if (!gf2_add_xor2_dep(S, lb, lo, 0u, d, out_conf)) return 0;
        if (!gf2_add_xor2_dep(S, lc, lo, 0u, d, out_conf)) return 0;
        REC_X2(lb, lo); REC_X2(lc, lo);
        if (S->trail_len > bef || S->val_trail_len > vbef) *ch_p = 1;
        act->w[idx>>6] &= ~(1ULL<<(idx&63)); return 1;
    }
    int eob = (vo >= 0 && vb >= 0) ? (d = dep_pair(S, lo, lb), vo ^ vb) : (need_xor2 ? gf2_eval_xor2_dep(S, lo, lb, &d) : -1);
    if (eob == 1) {
        if (!gf2_add_xor2_dep(S, la, lo, 0u, d, out_conf)) return 0;
        if (!gf2_add_xor2_dep(S, lc, lo, 0u, d, out_conf)) return 0;
        REC_X2(la, lo); REC_X2(lc, lo);
        if (S->trail_len > bef || S->val_trail_len > vbef) *ch_p = 1;
        act->w[idx>>6] &= ~(1ULL<<(idx&63)); return 1;
    }
    #undef REC_X2
    return 1;
}

static int prop_all(R39Solver *S, GM64 *act, int do_full, int q_start, DepSet *out_conf) {
    int top_gw = (S->n_maj + 63) >> 6;
    int q_head = q_start;
    int need_xor2 = (do_full >= 2);
    for (int pass = 0;; pass++) {
        int ch = 0, ch_xor2 = 0;
        /* 0. CSR XOR-unit + MAJ-watch queue over newly fixed variables */
        while (q_head < S->val_trail_len) {
            uint16_t uv = S->val_trail[q_head++];
            uint32_t xb = S->xor_off[uv], xe = S->xor_off[uv + 1];
            for (uint32_t xi = xb; xi < xe; xi++) {
                const R39Xor *x = &S->xors[S->xor_adj[xi]];
                int unk = -1, cnt_u = 0;
                uint8_t p = x->rhs;
                DepSet xd = dep_zero();
                for (int k = 0; k < x->nv; k++) {
                    uint16_t w = x->v[k];
                    int8_t vw = S->val[w];
                    if (vw < 0) { unk = (int)w; if (++cnt_u >= 2) break; }
                    else { p ^= (uint8_t)vw; dep_or(&xd, S->val_dep[w]); }
                }
                if (cnt_u >= 2) continue;
                if (cnt_u == 0) {
                    if (p) { if (out_conf) *out_conf = xd; return 0; }
                } else {
                    if (S->dyn_xor) {
                        Lit ul = { (uint16_t)unk, 0 };
                        if (!gf2_add_eq_lits_dep(S, 1, &ul, p, xd, out_conf)) return 0;
                    }
                    if (S->val[unk] < 0) {
                        S->val[unk] = (int8_t)p;
                        S->val_dep[unk] = xd;
                        S->val_trail[S->val_trail_len++] = (uint16_t)unk;
                    }
                    ch = 1;
                }
            }
            uint32_t mb = S->maj_off[uv], me = S->maj_off[uv + 1];
            for (uint32_t mi = mb; mi < me; mi++) {
                int idx = (int)S->maj_adj[mi];
                if (!((act->w[idx >> 6] >> (idx & 63)) & 1ULL)) continue;
                int dummy_cx = 0;
                if (!check_maj_gate_fast(S, act, idx, 0, &ch, &dummy_cx, out_conf)) return 0;
                if (dummy_cx) S->dyn_xor = 1;
            }
        }
        /* 2. Global MAJ sweep ONLY at root / when non-unit XOR2 deduced */
        if (need_xor2) {
            for (int wi = 0; wi < top_gw; wi++) {
                uint64_t rem = act->w[wi];
                while (rem) {
                    int idx = (wi << 6) + __builtin_ctzll(rem);
                    rem &= rem - 1ULL;
                    if (!check_maj_gate_fast(S, act, idx, 1, &ch, &ch_xor2, out_conf)) return 0;
                    if (ch_xor2) S->dyn_xor = 1;
                }
            }
        }
        /* 3. Cross-word concrete multi-operand carry-DP tightening across ConcEqs */
        if (do_full >= 1 && (pass == 0 || ch)) {
            for (int ei = 0; ei < S->n_conc_eqs; ei++) {
                const ConcEq *ce = &S->conc_eqs[ei];
                uint32_t fm[6], fv[6], om[6];
                uint32_t *pfm[6], *pfv[6];
                DepSet cd = dep_zero();
                for (int j = 0; j < ce->nt; j++) {
                    uint32_t m = 0, v = 0;
                    for (int b = 0; b < 32; b++) {
                        Lit lb = ce->terms[j].b[b];
                        if (lb.v == V_CONST) { m |= (1u << b); if (lb.c) v |= (1u << b); }
                        else if (S->val[lb.v] >= 0) {
                            int r = S->val[lb.v] ^ lb.c;
                            m |= (1u << b); if (r) v |= (1u << b); dep_or(&cd, S->val_dep[lb.v]);
                        }
                    }
                    fm[j] = om[j] = m; fv[j] = v;
                    pfm[j] = &fm[j]; pfv[j] = &fv[j];
                }
                int dchg = 0;
                if (!r39_prop_concsum(ce->nt, pfm, pfv, ce->sgns, ce->rhs, &dchg)) {
                    S->concsum_prunes++;
                    if (out_conf) *out_conf = cd;
                    return 0;
                }
                if (dchg) {
                    for (int j = 0; j < ce->nt; j++) {
                        uint32_t nw = fm[j] & ~om[j];
                        while (nw) {
                            int b = __builtin_ctz(nw); nw &= nw - 1u;
                            uint8_t val = (uint8_t)((fv[j] >> b) & 1u);
                            Lit lb = ce->terms[j].b[b];
                            if (lb.v != V_CONST) {
                                uint8_t vv = val ^ lb.c;
                                if (S->dyn_xor && !gf2_add_eq_lits_dep(S, 1, &lb, val, cd, out_conf)) return 0;
                                if (S->val[lb.v] < 0) {
                                    S->val[lb.v] = (int8_t)vv; S->val_dep[lb.v] = cd;
                                    S->val_trail[S->val_trail_len++] = lb.v;
                                } else if ((uint8_t)S->val[lb.v] != vv) {
                                    if (out_conf) { *out_conf = cd; dep_or(out_conf, S->val_dep[lb.v]); }
                                    return 0;
                                }
                                ch = 1;
                            }
                        }
                    }
                }
            }
        }
        need_xor2 = ch_xor2;
        if (!ch && q_head >= S->val_trail_len) break;
    }
    return 1;
}

static inline uint32_t eval_w32_vals(const W32 *W, const uint8_t *vals) {
    uint32_t res = 0;
    for (int b = 0; b < 32; b++) {
        uint8_t bit = (W->b[b].v == V_CONST) ? W->b[b].c : (vals[W->b[b].v] ^ W->b[b].c);
        if (bit) res |= (1u << b);
    }
    return res;
}

static int verify_pinl_freer_vals(R39Solver *S, const uint8_t *vals) {
    uint32_t A0[26] = {0}, A1[26] = {0}, E0[26] = {0}, E1[26] = {0};
    for (int i = 10; i <= 22; i++) { A0[i] = eval_w32_vals(&S->A0[i], vals); A1[i] = eval_w32_vals(&S->A1[i], vals); }
    for (int i = 11; i <= 24; i++) { E0[i] = eval_w32_vals(&S->E0[i], vals); E1[i] = eval_w32_vals(&S->E1[i], vals); }
    for (int i = 13; i >= 11; i--) {
        A0[i-4] = E0[i] - A0[i] + r39_S0(A0[i-1]) + r39_MAJ(A0[i-1], A0[i-2], A0[i-3]);
        A1[i-4] = E1[i] - A1[i] + r39_S0(A1[i-1]) + r39_MAJ(A1[i-1], A1[i-2], A1[i-3]);
        if (A0[i-4] != A1[i-4]) return 0;
    }
    for (int idx = 14; idx <= 21; idx++) {
        uint32_t l0 = E0[idx] + r39_S0(A0[idx-1]) + r39_MAJ(A0[idx-1], A0[idx-2], A0[idx-3]);
        uint32_t r0 = A0[idx-4] + A0[idx];
        uint32_t l1 = E1[idx] + r39_S0(A1[idx-1]) + r39_MAJ(A1[idx-1], A1[idx-2], A1[idx-3]);
        uint32_t r1 = A1[idx-4] + A1[idx];
        if (l0 != r0 || l1 != r1) return 0;
    }
    if (S->pinl_opt.enforce_ae22) {
        uint32_t l0 = E0[22] + r39_S0(A0[21]) + r39_MAJ(A0[21], A0[20], A0[19]);
        uint32_t l1 = E1[22] + r39_S0(A1[21]) + r39_MAJ(A1[21], A1[20], A1[19]);
        if (l0 != A0[18] + A0[22] || l1 != A1[18] + A1[22]) return 0;
    }
    R39Witness wit; memset(&wit, 0, sizeof(wit));
    memcpy(wit.A0, A0, sizeof(A0)); memcpy(wit.A1, A1, sizeof(A1));
    memcpy(wit.E0, E0, sizeof(E0)); memcpy(wit.E1, E1, sizeof(E1));
    /* Check W[9..10] diffs & extract W[11..20] */
    uint32_t t1_9_0  = E0[13] - A0[9]  - r39_S1(E0[12]) - r39_CH(E0[12],E0[11],E0[11]); /* only diff cancels E12..11 */
    (void)t1_9_0;
    if ((E1[13] - E0[13]) - (r39_S1(E1[12]) - r39_S1(E0[12])) != S->sp->dW[9]) return 0;
    if ((E1[14] - E0[14]) - ((r39_S1(E1[13]) - r39_S1(E0[13])) +
        (r39_CH(E1[13],E1[12],E1[11]) - r39_CH(E0[13],E0[12],E0[11]))) != S->sp->dW[10]) return 0;
    for (int r = 11; r <= 20; r++) {
        int i = r + 4;
        wit.W0[r] = E0[i] - A0[i-4] - E0[i-4] - r39_S1(E0[i-1]) - r39_CH(E0[i-1],E0[i-2],E0[i-3]) - R39_K[r];
        wit.W1[r] = E1[i] - A1[i-4] - E1[i-4] - r39_S1(E1[i-1]) - r39_CH(E1[i-1],E1[i-2],E1[i-3]) - R39_K[r];
        if (r <= 17 && (wit.W1[r] - wit.W0[r]) != S->sp->dW[r]) return 0;
        if (r >= 18 && !S->pinl_opt.enforce_ae22 && r == 18) continue;
        if (r >= 18 && S->pinl_opt.enforce_ae22 && wit.W1[r] != wit.W0[r]) return 0;
    }
    /* Compute r=19..21 A0[23], dE25 check */
    wit.A0[23] = E0[23] - A0[19] + r39_S0(A0[22]) + r39_MAJ(A0[22], A0[21], A0[20]);
    wit.A1[23] = E1[23] - A1[19] + r39_S0(A1[22]) + r39_MAJ(A1[22], A1[21], A1[20]);
    if (wit.A0[23] != wit.A1[23]) return 0;
    uint32_t d_r21 = (E1[21] - E0[21]) + (r39_S1(E1[24]) - r39_S1(E0[24])) +
                     (r39_CH(E1[24], E1[23], E1[22]) - r39_CH(E0[24], E0[23], E0[22]));
    if (d_r21 != 0u) return 0;
    if (S->pinl_opt.hw17_max >= 0 && __builtin_popcount(E0[21] ^ E1[21]) > S->pinl_opt.hw17_max) return 0;
    if (S->pinl_opt.hw15_max >= 0 && __builtin_popcount(E0[19] ^ E1[19]) > S->pinl_opt.hw15_max) return 0;
    if (S->pinl_opt.hw16_max >= 0 && __builtin_popcount(E0[20] ^ E1[20]) > S->pinl_opt.hw16_max) return 0;
    if (S->pinl_opt.enforce_a24) {
        int b = S->sp->is_b31 ? 31 : 30;
        if (((wit.A0[23] ^ wit.A0[21]) >> b) & 1u) return 0;
    }
    wit.ds0_11_obs = r39_s0(wit.W1[11]) - r39_s0(wit.W0[11]);
    if (S->out_wit) *S->out_wit = wit;
    return 1;
}

static int verify_full_vals(R39Solver *S, const uint8_t *vals) {
    if (S->is_pinl_freer) return verify_pinl_freer_vals(S, vals);
    uint32_t A0[26] = {0}, A1[26] = {0}, E0[26] = {0}, E1[26] = {0};
    for (int i = 10; i <= 21; i++) { A0[i] = eval_w32_vals(&S->A0[i], vals); A1[i] = eval_w32_vals(&S->A1[i], vals); }
    for (int i = 11; i <= 21; i++) { E0[i] = eval_w32_vals(&S->E0[i], vals); E1[i] = eval_w32_vals(&S->E1[i], vals); }
    for (int i = 13; i >= 11; i--) {
        A0[i-4] = E0[i] - A0[i] + r39_S0(A0[i-1]) + r39_MAJ(A0[i-1], A0[i-2], A0[i-3]);
        A1[i-4] = A0[i-4];
    }
    R39Witness wit; memset(&wit, 0, sizeof(wit));
    memcpy(wit.A0, A0, sizeof(A0)); memcpy(wit.A1, A1, sizeof(A1));
    memcpy(wit.E0, E0, sizeof(E0)); memcpy(wit.E1, E1, sizeof(E1));
    for (int r = 11; r <= 17; r++) {
        int i = r + 4;
        wit.W0[r] = E0[i] - A0[i-4] - E0[i-4] - r39_S1(E0[i-1]) - r39_CH(E0[i-1],E0[i-2],E0[i-3]) - R39_K[r];
        wit.W1[r] = E1[i] - A1[i-4] - E1[i-4] - r39_S1(E1[i-1]) - r39_CH(E1[i-1],E1[i-2],E1[i-3]) - R39_K[r];
    }
    wit.ds0_11_obs = r39_s0(wit.W1[11]) - r39_s0(wit.W0[11]);
    int chk_w = (S->inc_w_mask != 0u) ? 1 : 0;
    if (r39_verify_witness(S->sp, &wit, chk_w, NULL, 0)) {
        if (S->out_wit) *S->out_wit = wit;
        return 1;
    }
    return 0;
}

/* ==================== Embedded 2-WL 1-UIP VSIDS + ConcEq Theory Core ==================== */
typedef struct { uint32_t cref; uint32_t blocker; } CWatch;
typedef struct { CWatch *d; uint32_t sz, cap; } CWVec;

typedef struct {
    int nv;
    int8_t  assign[R39_MAX_V];
    uint8_t phase[R39_MAX_V];
    uint8_t seen[R39_MAX_V];
    int     level[R39_MAX_V];
    uint32_t reason[R39_MAX_V];

    uint32_t trail[R39_MAX_V];
    int trail_len, q_head;
    int trail_lim[R39_MAX_V];
    int n_dl;

    uint32_t *cl;
    uint32_t cl_sz, cl_cap;
    int alloc_err;
    int enc_err;
    CWVec watches[2 * R39_MAX_V];

    double act[R39_MAX_V];
    double var_inc;
    int heap[R39_MAX_V], hpos[R39_MAX_V], hsz;
} R39Cdcl;

static inline int cdcl_lit_val(const R39Cdcl *C, uint32_t lit) {
    int8_t a = C->assign[lit >> 1];
    return (a < 0) ? -1 : ((int)a ^ (int)(lit & 1u));
}

static inline int cw_push(R39Cdcl *C, CWVec *v, uint32_t cref, uint32_t blocker) {
    if (v->sz == v->cap) {
        uint32_t ncap = v->cap ? v->cap * 2 : 8;
        CWatch *np = (CWatch *)realloc(v->d, ncap * sizeof(CWatch));
        if (!np) { C->alloc_err = 1; return 0; }
        v->d = np; v->cap = ncap;
    }
    v->d[v->sz++] = (CWatch){ cref, blocker };
    return 1;
}

static void heap_up(R39Cdcl *C, int i) {
    int x = C->heap[i];
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (C->act[C->heap[p]] >= C->act[x]) break;
        C->heap[i] = C->heap[p]; C->hpos[C->heap[i]] = i;
        i = p;
    }
    C->heap[i] = x; C->hpos[x] = i;
}

static void heap_down(R39Cdcl *C, int i) {
    int x = C->heap[i];
    for (;;) {
        int c = (i << 1) + 1;
        if (c >= C->hsz) break;
        if (c + 1 < C->hsz && C->act[C->heap[c + 1]] > C->act[C->heap[c]]) c++;
        if (C->act[x] >= C->act[C->heap[c]]) break;
        C->heap[i] = C->heap[c]; C->hpos[C->heap[i]] = i;
        i = c;
    }
    C->heap[i] = x; C->hpos[x] = i;
}

static inline void heap_insert(R39Cdcl *C, int v) {
    if (C->hpos[v] >= 0) return;
    int i = C->hsz++;
    C->heap[i] = v; C->hpos[v] = i;
    heap_up(C, i);
}

static inline void cdcl_bump(R39Cdcl *C, int v) {
    C->act[v] += C->var_inc;
    if (C->act[v] > 1e100) {
        for (int i = 0; i < C->nv; i++) C->act[i] *= 1e-100;
        C->var_inc *= 1e-100;
    }
    if (C->hpos[v] >= 0) heap_up(C, C->hpos[v]);
}

static inline int cdcl_enqueue(R39Cdcl *C, uint32_t lit, uint32_t reason_cref) {
    int v = (int)(lit >> 1);
    int val = (int)((lit & 1u) ^ 1u);
    if (C->assign[v] >= 0) return (C->assign[v] == val);
    C->assign[v] = (int8_t)val;
    C->level[v] = C->n_dl;
    C->reason[v] = reason_cref;
    C->trail[C->trail_len++] = lit;
    return 1;
}

static uint32_t cdcl_alloc_clause(R39Cdcl *C, int n, const uint32_t *lits, int watch) {
    if (C->alloc_err || C->enc_err) return UINT32_MAX;
    if (C->cl_sz + (uint32_t)(n + 2) > C->cl_cap) {
        uint32_t ncap = C->cl_cap ? C->cl_cap * 2 : (1u << 21);
        uint32_t *np = (uint32_t *)realloc(C->cl, (size_t)ncap * sizeof(uint32_t));
        if (!np) { C->alloc_err = 1; return UINT32_MAX; }
        C->cl = np; C->cl_cap = ncap;
    }
    uint32_t cref = C->cl_sz;
    C->cl[C->cl_sz++] = (uint32_t)n;
    for (int i = 0; i < n; i++) C->cl[C->cl_sz++] = lits[i];
    if (watch && n >= 2) {
        if (!cw_push(C, &C->watches[lits[0] ^ 1u], cref, lits[1]) ||
            !cw_push(C, &C->watches[lits[1] ^ 1u], cref, lits[0]))
            return UINT32_MAX;
    }
    return cref;
}

static int cdcl_add_clause(R39Cdcl *C, int n_in, const uint32_t *in_lits) {
    if (n_in > 32) { C->enc_err = 1; return 0; }
    uint32_t buf[32]; int n = 0;
    for (int i = 0; i < n_in; i++) {
        uint32_t l = in_lits[i];
        int dup = 0;
        for (int j = 0; j < n; j++) {
            if (buf[j] == l) { dup = 1; break; }
            if ((buf[j] ^ 1u) == l) return 1;
        }
        if (!dup) buf[n++] = l;
    }
    if (n == 0) return 0;
    if (n == 1) return cdcl_enqueue(C, buf[0], UINT32_MAX);
    return cdcl_alloc_clause(C, n, buf, 1) != UINT32_MAX;
}

static int cdcl_add_lit_clause(R39Cdcl *C, int nl, const Lit *ls, const uint8_t *want_val) {
    if (nl > 16) { C->enc_err = 1; return 0; }
    uint32_t lits[16]; int k = 0;
    for (int i = 0; i < nl; i++) {
        if (ls[i].v == V_CONST) {
            if (ls[i].c == want_val[i]) return 1;
            continue;
        }
        uint8_t neg = (uint8_t)(ls[i].c ^ want_val[i] ^ 1u);
        lits[k++] = ((uint32_t)ls[i].v << 1) | (uint32_t)neg;
    }
    return cdcl_add_clause(C, k, lits);
}

static uint32_t cdcl_propagate(R39Cdcl *C) {
    while (C->q_head < C->trail_len) {
        uint32_t p = C->trail[C->q_head++];
        CWVec *ws = &C->watches[p];
        uint32_t i = 0, j = 0, end = ws->sz;
        uint32_t false_lit = p ^ 1u;
        while (i < end) {
            CWatch w = ws->d[i++];
            if (cdcl_lit_val(C, w.blocker) == 1) { ws->d[j++] = w; continue; }
            uint32_t *c = &C->cl[w.cref + 1];
            uint32_t sz = C->cl[w.cref];
            if (c[0] == false_lit) { c[0] = c[1]; c[1] = false_lit; }
            uint32_t first = c[0];
            if (cdcl_lit_val(C, first) == 1) { ws->d[j++] = (CWatch){ w.cref, first }; continue; }
            int moved = 0;
            for (uint32_t k = 2; k < sz; k++) {
                if (cdcl_lit_val(C, c[k]) != 0) {
                    c[1] = c[k]; c[k] = false_lit;
                    if (!cw_push(C, &C->watches[c[1] ^ 1u], w.cref, first)) {
                        ws->d[j++] = (CWatch){ w.cref, first };
                        while (i < end) ws->d[j++] = ws->d[i++];
                        ws->sz = j;
                        C->q_head = C->trail_len;
                        return UINT32_MAX;
                    }
                    moved = 1; break;
                }
            }
            if (moved) continue;
            ws->d[j++] = (CWatch){ w.cref, first };
            if (cdcl_lit_val(C, first) == 0) {
                while (i < end) ws->d[j++] = ws->d[i++];
                ws->sz = j;
                C->q_head = C->trail_len;
                return w.cref;
            }
            cdcl_enqueue(C, first, w.cref);
        }
        ws->sz = j;
    }
    return UINT32_MAX;
}

static void cdcl_cancel_until(R39Cdcl *C, int lvl) {
    while (C->n_dl > lvl) {
        int lim = C->trail_lim[--C->n_dl];
        while (C->trail_len > lim) {
            uint32_t l = C->trail[--C->trail_len];
            int v = (int)(l >> 1);
            C->phase[v] = (uint8_t)C->assign[v];
            C->assign[v] = -1;
            C->reason[v] = UINT32_MAX;
            heap_insert(C, v);
        }
        C->q_head = C->trail_len;
    }
}

static int cdcl_lit_redundant(R39Cdcl *C, uint32_t p, uint64_t abs_lvls, uint32_t *toclr, int *ntc) {
    uint32_t stk[512]; int sp = 0, top_tc = *ntc;
    stk[sp++] = p;
    while (sp > 0) {
        uint32_t q = stk[--sp];
        uint32_t cr = C->reason[q >> 1];
        if (cr == UINT32_MAX) {
            while (*ntc > top_tc) C->seen[toclr[--(*ntc)] >> 1] = 0;
            return 0;
        }
        uint32_t sz = C->cl[cr], *c = &C->cl[cr + 1];
        for (uint32_t j = 1; j < sz; j++) {
            int v = (int)(c[j] >> 1);
            if (C->seen[v] || C->level[v] == 0) continue;
            if (C->reason[v] != UINT32_MAX && ((abs_lvls >> (C->level[v] & 63)) & 1ULL) && sp < 512) {
                C->seen[v] = 1; toclr[(*ntc)++] = c[j]; stk[sp++] = c[j];
            } else {
                while (*ntc > top_tc) C->seen[toclr[--(*ntc)] >> 1] = 0;
                return 0;
            }
        }
    }
    return 1;
}

static void cdcl_analyze(R39Cdcl *C, uint32_t confl_cref, uint32_t *out_learnt, int *out_sz, int *out_bt, int *out_lbd) {
    int pathC = 0, idx = C->trail_len - 1, lsz = 1, ntc = 0;
    uint32_t toclr[4096];
    uint32_t p = UINT32_MAX;
    uint32_t c_ref = confl_cref;
    do {
        uint32_t *c = &C->cl[c_ref + 1];
        uint32_t sz = C->cl[c_ref];
        for (uint32_t j = (p == UINT32_MAX) ? 0 : 1; j < sz; j++) {
            uint32_t q = c[j];
            int v = (int)(q >> 1);
            if (!C->seen[v] && C->level[v] > 0) {
                cdcl_bump(C, v);
                C->seen[v] = 1;
                if (C->level[v] >= C->n_dl) pathC++;
                else { out_learnt[lsz++] = q; toclr[ntc++] = q; }
            }
        }
        while (!C->seen[C->trail[idx] >> 1]) idx--;
        p = C->trail[idx--];
        C->seen[p >> 1] = 0;
        c_ref = C->reason[p >> 1];
        pathC--;
    } while (pathC > 0 && c_ref != UINT32_MAX);
    out_learnt[0] = p ^ 1u;

    /* Recursive conflict clause minimization */
    uint64_t abs_lvls = 0;
    for (int j = 1; j < lsz; j++) abs_lvls |= 1ULL << (C->level[out_learnt[j] >> 1] & 63);
    int k = 1;
    for (int j = 1; j < lsz; j++) {
        if (C->reason[out_learnt[j] >> 1] == UINT32_MAX || !cdcl_lit_redundant(C, out_learnt[j], abs_lvls, toclr, &ntc)) {
            out_learnt[k++] = out_learnt[j];
        }
    }
    lsz = k;
    for (int j = 0; j < ntc; j++) C->seen[toclr[j] >> 1] = 0;

    int bt = 0, lbd = 1;
    if (lsz > 1) {
        int max_i = 1; bt = C->level[out_learnt[1] >> 1];
        for (int j = 2; j < lsz; j++) {
            if (C->level[out_learnt[j] >> 1] > bt) { bt = C->level[out_learnt[j] >> 1]; max_i = j; }
        }
        uint32_t tmp = out_learnt[1]; out_learnt[1] = out_learnt[max_i]; out_learnt[max_i] = tmp;
        static uint32_t lbd_seen[R39_MAX_DL + 64], lbd_ctr = 0;
        if (++lbd_ctr == 0) { memset(lbd_seen, 0, sizeof(lbd_seen)); lbd_ctr = 1; }
        for (int j = 1; j < lsz; j++) {
            int lv = C->level[out_learnt[j] >> 1];
            int idx_l = (lv < R39_MAX_DL + 64) ? lv : (R39_MAX_DL + 63);
            if (lbd_seen[idx_l] != lbd_ctr) { lbd_seen[idx_l] = lbd_ctr; lbd++; }
        }
    }
    *out_sz = lsz; *out_bt = bt; *out_lbd = lbd;
}

static uint32_t cdcl_concsum_check(R39Solver *S, R39Cdcl *C, int *out_unit_pushed) {
    *out_unit_pushed = 0;
    for (int ei = 0; ei < S->n_conc_eqs; ei++) {
        const ConcEq *ce = &S->conc_eqs[ei];
        if (ce->nt > 5 && C->n_dl > 0) continue;
        uint32_t fm[6], fv[6], om[6];
        uint32_t *pfm[6], *pfv[6];
        for (int j = 0; j < ce->nt; j++) {
            uint32_t m = 0, v = 0;
            for (int b = 0; b < 32; b++) {
                Lit lb = ce->terms[j].b[b];
                if (lb.v == V_CONST) { m |= (1u << b); if (lb.c) v |= (1u << b); }
                else if (C->assign[lb.v] >= 0) {
                    int r = C->assign[lb.v] ^ lb.c;
                    m |= (1u << b); if (r) v |= (1u << b);
                }
            }
            fm[j] = om[j] = m; fv[j] = v;
            pfm[j] = &fm[j]; pfv[j] = &fv[j];
        }
        int dchg = 0;
        if (!r39_prop_concsum(ce->nt, pfm, pfv, ce->sgns, ce->rhs, &dchg)) {
            S->concsum_prunes++;
            uint32_t clits[256]; int ncl = 0, max_l = 0;
            for (int j = 0; j < ce->nt; j++) {
                uint32_t m = om[j];
                while (m) {
                    int b = __builtin_ctz(m); m &= m - 1u;
                    uint16_t vv = ce->terms[j].b[b].v;
                    if (vv != V_CONST && C->level[vv] > 0) {
                        uint32_t fl = ((uint32_t)vv << 1) | (uint32_t)C->assign[vv];
                        int dup = 0; for (int q = 0; q < ncl; q++) if (clits[q] == fl) dup = 1;
                        if (!dup && ncl < 256) {
                            if (C->level[vv] > max_l) max_l = C->level[vv];
                            clits[ncl++] = fl;
                        }
                    }
                }
            }
            if (ncl == 0) return UINT32_MAX - 1u; /* root conflict */
            if (max_l < C->n_dl) cdcl_cancel_until(C, max_l);
            if (ncl == 1) {
                uint32_t u = clits[0];
                cdcl_cancel_until(C, 0);
                if (!cdcl_enqueue(C, u, UINT32_MAX)) return UINT32_MAX - 1u;
                *out_unit_pushed = 1;
                return UINT32_MAX;
            }
            return cdcl_alloc_clause(C, ncl, clits, 0);
        }
        if (dchg) {
            for (int j = 0; j < ce->nt; j++) {
                uint32_t nw = fm[j] & ~om[j];
                while (nw) {
                    int b = __builtin_ctz(nw); nw &= nw - 1u;
                    Lit lb = ce->terms[j].b[b];
                    if (lb.v == V_CONST || C->assign[lb.v] >= 0) continue;
                    uint8_t need = (uint8_t)(((fv[j] >> b) & 1u) ^ lb.c);
                    uint32_t tlit = ((uint32_t)lb.v << 1) | (uint32_t)(need ^ 1u);
                    uint32_t rbuf[256]; rbuf[0] = tlit; int rsz = 1, max_i = -1, max_l = 0;
                    for (int jj = 0; jj < ce->nt; jj++) {
                        uint32_t m = om[jj];
                        while (m) {
                            int bb = __builtin_ctz(m); m &= m - 1u;
                            uint16_t vv = ce->terms[jj].b[bb].v;
                            if (vv != V_CONST && C->level[vv] > 0) {
                                uint32_t fl = ((uint32_t)vv << 1) | (uint32_t)C->assign[vv];
                                int dup = 0; for (int q = 0; q < rsz; q++) if (rbuf[q] == fl) dup = 1;
                                if (!dup && rsz < 256) {
                                    if (C->level[vv] > max_l) { max_l = C->level[vv]; max_i = rsz; }
                                    rbuf[rsz++] = fl;
                                }
                            }
                        }
                    }
                    if (rsz == 1) {
                        cdcl_cancel_until(C, 0);
                        if (!cdcl_enqueue(C, tlit, UINT32_MAX)) return UINT32_MAX - 1u;
                        *out_unit_pushed = 1;
                        return UINT32_MAX;
                    } else {
                        if (max_l < C->n_dl) cdcl_cancel_until(C, max_l);
                        uint32_t tmp = rbuf[1]; rbuf[1] = rbuf[max_i]; rbuf[max_i] = tmp;
                        uint32_t rref = cdcl_alloc_clause(C, rsz, rbuf, 1);
                        if (rref == UINT32_MAX) return UINT32_MAX;
                        if (!cdcl_enqueue(C, tlit, rref)) return rref;
                        *out_unit_pushed = 1;
                    }
                }
            }
        }
    }
    return UINT32_MAX;
}

static inline uint32_t cdcl_luby(uint32_t x) {
    uint32_t size = 1, seq = 0;
    while (size < x + 1u) { seq++; size = 2u * size + 1u; }
    while (size - 1u != x) {
        size = (size - 1u) >> 1; seq--; x = x % size;
    }
    return 1u << seq;
}

static int cdcl_solve(R39Solver *S, const GM64 *act, double deadline) {
    R39Cdcl *C = (R39Cdcl *)calloc(1, sizeof(R39Cdcl));
    if (!C) { S->status = R39_STATUS_ALLOC_ERROR; return 0; }
    C->nv = S->n_vars;
    C->var_inc = 1.0;
    memset(C->assign, -1, sizeof(C->assign));
    memset(C->reason, 0xFF, sizeof(C->reason));
    memset(C->hpos, -1, sizeof(C->hpos));
    for (int v = 0; v < C->nv; v++) {
        C->phase[v] = (uint8_t)(v & 1);
        C->act[v] = (v < S->n_prim) ? 1e-3 : 0.0;
        heap_insert(C, v);
    }

    int ok = 1;
    R39Status st_out = R39_STATUS_UNKNOWN;
    /* 1. Root unit assignments deduced by GF(2) / prop_all */
    for (int v = 0; v < S->n_vars && ok; v++) {
        if (S->val[v] >= 0) {
            uint32_t ul = ((uint32_t)v << 1) | (uint32_t)(S->val[v] ^ 1);
            ok = cdcl_enqueue(C, ul, UINT32_MAX);
        }
    }
    /* 2. Expand all Xors (2..4 lits) into CNF */
    for (int i = 0; i < S->n_xors && ok; i++) {
        const R39Xor *x = &S->xors[i];
        int nv = (int)x->nv;
        for (int mask = 0; mask < (1 << nv) && ok; mask++) {
            if ((__builtin_parity((unsigned)mask) ^ (int)x->rhs) == 0) continue;
            uint32_t lits[4];
            for (int k = 0; k < nv; k++) lits[k] = ((uint32_t)x->v[k] << 1) | (uint32_t)((mask >> k) & 1);
            ok = cdcl_add_clause(C, nv, lits);
        }
    }
    /* 3. Expand all MAJ gates into CNF */
    for (int i = 0; i < S->n_maj && ok; i++) {
        (void)act;
        const R39Maj *g = &S->maj[i];
        Lit ls[3];
        uint8_t w1[3] = {0,0,1}, w0[3] = {1,1,0};
        Lit a = {g->a, g->ca}, b = {g->b, g->cb}, c = {g->c, g->cc}, o = {g->o, g->co};
        ls[0]=a; ls[1]=b; ls[2]=o; ok = ok && cdcl_add_lit_clause(C, 3, ls, w1);
        ls[0]=a; ls[1]=c; ls[2]=o; ok = ok && cdcl_add_lit_clause(C, 3, ls, w1);
        ls[0]=b; ls[1]=c; ls[2]=o; ok = ok && cdcl_add_lit_clause(C, 3, ls, w1);
        ls[0]=a; ls[1]=b; ls[2]=o; ok = ok && cdcl_add_lit_clause(C, 3, ls, w0);
        ls[0]=a; ls[1]=c; ls[2]=o; ok = ok && cdcl_add_lit_clause(C, 3, ls, w0);
        ls[0]=b; ls[1]=c; ls[2]=o; ok = ok && cdcl_add_lit_clause(C, 3, ls, w0);
    }
    /* 4. Expand extra CNF clauses (e.g., sequential-counter cardinality constraints) */
    for (uint32_t p = 0; p < S->ecl_sz && ok; ) {
        int nl = (int)S->ecl[p++];
        if (nl <= 0 || nl > 16 || p + (uint32_t)nl > S->ecl_sz) {
            C->enc_err = 1; ok = 0; break;
        }
        Lit ls[16]; uint8_t want1[16];
        for (int k = 0; k < nl; k++) {
            uint32_t enc = S->ecl[p++];
            ls[k] = (Lit){ (uint16_t)(enc >> 1), (uint8_t)(enc & 1u) };
            want1[k] = 1u;
        }
        ok = cdcl_add_lit_clause(C, nl, ls, want1);
    }
    if (!ok) st_out = C->alloc_err ? R39_STATUS_ALLOC_ERROR : (C->enc_err ? R39_STATUS_ENCODING_ERROR : R39_STATUS_UNSAT_ROOT);

    uint32_t *learnt = (uint32_t *)malloc((size_t)(C->nv + 4) * sizeof(uint32_t));
    uint32_t orig_cl_end = C->cl_sz;
    uint32_t *l_refs = (uint32_t *)malloc(16384 * sizeof(uint32_t));
    uint16_t *l_lbd  = (uint16_t *)malloc(16384 * sizeof(uint16_t));
    uint32_t nl_cur = 0, nl_cap = 16384, next_reduce = 8000;
    uint64_t conflicts = 0, next_restart = 256, luby_idx = 0;
    int last_conc_tlen = -999, solved = 0;
    if (ok && (!learnt || !l_refs || !l_lbd)) { ok = 0; st_out = R39_STATUS_ALLOC_ERROR; }

    while (ok) {
        uint32_t confl = cdcl_propagate(C);
        if (confl == UINT32_MAX && !C->alloc_err && (C->n_dl == 0 || ((conflicts & 127ULL) == 0ULL && C->trail_len - last_conc_tlen >= 64))) {
            int pushed = 0;
            confl = cdcl_concsum_check(S, C, &pushed);
            last_conc_tlen = C->trail_len;
            if (C->alloc_err) { ok = 0; st_out = R39_STATUS_ALLOC_ERROR; break; }
            if (C->enc_err) { ok = 0; st_out = R39_STATUS_ENCODING_ERROR; break; }
            if (confl == UINT32_MAX - 1u) { ok = 0; st_out = R39_STATUS_UNSAT_CDCL; break; }
            if (pushed && confl == UINT32_MAX) continue;
        }
        if (C->alloc_err) { ok = 0; st_out = R39_STATUS_ALLOC_ERROR; break; }
        if (C->enc_err) { ok = 0; st_out = R39_STATUS_ENCODING_ERROR; break; }
        if (confl != UINT32_MAX) {
            conflicts++;
            S->nodes = conflicts;
            if (C->n_dl == 0) { ok = 0; st_out = R39_STATUS_UNSAT_CDCL; break; }
            int lsz = 0, bt = 0, lbd = 1;
            cdcl_analyze(C, confl, learnt, &lsz, &bt, &lbd);
            cdcl_cancel_until(C, bt);
            if (lsz == 1) {
                if (!cdcl_enqueue(C, learnt[0], UINT32_MAX)) { ok = 0; st_out = R39_STATUS_UNSAT_CDCL; break; }
            } else {
                uint32_t cref = cdcl_alloc_clause(C, lsz, learnt, 1);
                if (cref == UINT32_MAX) { ok = 0; st_out = C->enc_err ? R39_STATUS_ENCODING_ERROR : R39_STATUS_ALLOC_ERROR; break; }
                cdcl_enqueue(C, learnt[0], cref);
                if (nl_cur == nl_cap) {
                    nl_cap *= 2;
                    uint32_t *nr = (uint32_t *)realloc(l_refs, nl_cap * sizeof(uint32_t));
                    uint16_t *nlb = (uint16_t *)realloc(l_lbd, nl_cap * sizeof(uint16_t));
                    if (!nr || !nlb) {
                        if (nr) l_refs = nr;
                        if (nlb) l_lbd = nlb;
                        ok = 0; st_out = R39_STATUS_ALLOC_ERROR; break;
                    }
                    l_refs = nr; l_lbd = nlb;
                }
                l_refs[nl_cur] = cref; l_lbd[nl_cur] = (uint16_t)lbd; nl_cur++;
            }
            C->var_inc /= 0.95;
            if (S->node_cap && S->nodes >= S->node_cap) { st_out = R39_STATUS_NODE_LIMIT; break; }
            if (deadline > 0.0 && (conflicts & 63ULL) == 0ULL && now_sec() >= deadline) { st_out = R39_STATUS_TIME_LIMIT; break; }
            if (nl_cur >= next_reduce) {
                cdcl_cancel_until(C, 0);
                for (int i = 0; i < 2 * C->nv; i++) C->watches[i].sz = 0;
                for (uint32_t i = 0; i < orig_cl_end && !C->alloc_err; ) {
                    uint32_t sz = C->cl[i];
                    if (sz >= 2) {
                        cw_push(C, &C->watches[C->cl[i + 1] ^ 1u], i, C->cl[i + 2]);
                        cw_push(C, &C->watches[C->cl[i + 2] ^ 1u], i, C->cl[i + 1]);
                    }
                    i += sz + 1;
                }
                uint32_t keep = 0;
                for (uint32_t i = 0; i < nl_cur && !C->alloc_err; i++) {
                    uint32_t cr = l_refs[i], sz = C->cl[cr];
                    if (l_lbd[i] <= 4 || sz <= 6 || i >= nl_cur / 2) {
                        l_refs[keep] = cr; l_lbd[keep] = l_lbd[i]; keep++;
                        if (sz >= 2) {
                            cw_push(C, &C->watches[C->cl[cr + 1] ^ 1u], cr, C->cl[cr + 2]);
                            cw_push(C, &C->watches[C->cl[cr + 2] ^ 1u], cr, C->cl[cr + 1]);
                        }
                    }
                }
                if (C->alloc_err) { ok = 0; st_out = R39_STATUS_ALLOC_ERROR; break; }
                nl_cur = keep;
                next_reduce = keep + 6000;
            }
            if (conflicts >= next_restart) {
                cdcl_cancel_until(C, 0);
                next_restart = conflicts + 256ULL * cdcl_luby((uint32_t)(++luby_idx));
            }
            continue;
        }
        int dec_v = -1;
        while (C->hsz > 0) {
            int top = C->heap[0];
            C->heap[0] = C->heap[--C->hsz];
            if (C->hsz > 0) { C->hpos[C->heap[0]] = 0; heap_down(C, 0); }
            C->hpos[top] = -1;
            if (C->assign[top] < 0) { dec_v = top; break; }
        }
        if (dec_v < 0) {
            uint8_t vals[R39_MAX_V];
            for (int v = 0; v < C->nv; v++) vals[v] = (uint8_t)(C->assign[v] > 0 ? 1 : 0);
            S->leaves++;
            if (S->nodes == 0) S->nodes = 1;
            if (verify_full_vals(S, vals)) { solved = 1; st_out = R39_STATUS_SAT; break; }
            ok = 0; st_out = R39_STATUS_MODEL_CHECK_FAILED; break;
        }
        if (deadline > 0.0 && (C->trail_len & 127) == 0 && now_sec() >= deadline) { st_out = R39_STATUS_TIME_LIMIT; break; }
        C->trail_lim[C->n_dl++] = C->trail_len;
        uint32_t dec_lit = ((uint32_t)dec_v << 1) | (uint32_t)(C->phase[dec_v] ^ 1u);
        cdcl_enqueue(C, dec_lit, UINT32_MAX);
    }

    free(l_refs); free(l_lbd);
    free(learnt);
    free(C->cl);
    for (int i = 0; i < 2 * C->nv; i++) free(C->watches[i].d);
    free(C);
    S->solved = solved;
    S->status = st_out;
    return solved;
}

static int ecl_push_clause(R39Solver *S, int nl, const Lit *ls) {
    if (nl <= 0 || nl > 16) {
        if (S->error_status == R39_STATUS_UNKNOWN) S->error_status = R39_STATUS_ENCODING_ERROR;
        return 0;
    }
    if (S->ecl_sz + (uint32_t)(nl + 1) > S->ecl_cap) {
        uint32_t ncap = S->ecl_cap ? S->ecl_cap * 2u : 4096u;
        while (ncap < S->ecl_sz + (uint32_t)(nl + 1)) ncap *= 2u;
        uint32_t *np = (uint32_t *)realloc(S->ecl, (size_t)ncap * sizeof(uint32_t));
        if (!np) {
            if (S->error_status == R39_STATUS_UNKNOWN) S->error_status = R39_STATUS_ALLOC_ERROR;
            return 0;
        }
        S->ecl = np; S->ecl_cap = ncap;
    }
    S->ecl[S->ecl_sz++] = (uint32_t)nl;
    for (int i = 0; i < nl; i++) S->ecl[S->ecl_sz++] = ((uint32_t)ls[i].v << 1) | (uint32_t)ls[i].c;
    return 1;
}

static int add_at_most_k_diff(R39Solver *S, const W32 *W0, const W32 *W1, int max_k, uint16_t *ad, int *na) {
    if (max_k < 0) return 1;
    Lit xs[32]; int n = 0, k = max_k;
    for (int b = 0; b < 32; b++) {
        Lit d;
        if (!add_xor2_lit(S, W0->b[b], W1->b[b], &d, ad, na)) return 0;
        if (d.v == V_CONST) { if (d.c) k--; }
        else xs[n++] = d;
    }
    if (k < 0) return 0;
    if (n <= k) return 1;
    if (k == 0) {
        for (int i = 0; i < n; i++) if (!gf2_add_eq_lits(S, 1, &xs[i], 0u, ad, na)) return 0;
        return 1;
    }
    /* Sinz (2005) sequential counter: at most k true among xs[0..n-1] (n >= 2, 1 <= k < n) */
    Lit prev_s[32];
    prev_s[0] = xs[0];
    for (int j = 1; j < k; j++) prev_s[j] = lit_const(0);
    for (int i = 1; i < n - 1; i++) {
        Lit cur_s[32];
        int lim = (i < k) ? i : (k - 1);
        for (int j = 0; j < k; j++) cur_s[j] = lit_const(0);
        for (int j = 0; j <= lim; j++) if (!alloc_var(S, &cur_s[j])) return 0;
        { Lit cl[2] = { lit_not(xs[i]), cur_s[0] }; if (!ecl_push_clause(S, 2, cl)) return 0; }
        { Lit cl[2] = { lit_not(prev_s[0]), cur_s[0] }; if (!ecl_push_clause(S, 2, cl)) return 0; }
        for (int j = 1; j <= lim; j++) {
            Lit cl1[3] = { lit_not(xs[i]), lit_not(prev_s[j - 1]), cur_s[j] };
            if (!ecl_push_clause(S, 3, cl1)) return 0;
            if (prev_s[j].v != V_CONST) {
                Lit cl2[2] = { lit_not(prev_s[j]), cur_s[j] };
                if (!ecl_push_clause(S, 2, cl2)) return 0;
            }
        }
        if (i >= k) {
            Lit cl_ov[2] = { lit_not(xs[i]), lit_not(prev_s[k - 1]) };
            if (!ecl_push_clause(S, 2, cl_ov)) return 0;
        }
        for (int j = 0; j < k; j++) prev_s[j] = cur_s[j];
    }
    {
        Lit cl_last[2] = { lit_not(xs[n - 1]), lit_not(prev_s[k - 1]) };
        if (!ecl_push_clause(S, 2, cl_last)) return 0;
    }
    return 1;
}

static void build_prim_order(R39Solver *S, int is_pinl) {
    S->n_prim = S->n_vars;
    uint8_t seen[R39_MAX_V]; memset(seen, 0, sizeof(seen));
    const W32 *wlist[] = {
        &S->A0[21], &S->A0[20], &S->A1[20], &S->A0[19], &S->A1[19],
        &S->A0[18], &S->A1[18], &S->A0[17], &S->A1[17],
        &S->A0[16], &S->A1[16], &S->A0[15], &S->A0[14],
        &S->A0[13], &S->A1[13], &S->A0[12], &S->A1[12],
        &S->A0[11], &S->A0[10],
        &S->E0[13], &S->E1[13], &S->E0[12], &S->E1[12], &S->E0[11],
        &S->E0[18], &S->E1[18], &S->E0[19], &S->E1[19],
        &S->E0[20], &S->E1[20], &S->E0[21], &S->E1[21],
        &S->E0[14], &S->E1[14], &S->E0[15], &S->E1[15],
        &S->E0[16], &S->E1[16], &S->E0[17], &S->E1[17],
        &S->A0[22], &S->A1[22], &S->E0[22], &S->E0[23], &S->E1[23],
        &S->E0[24], &S->E1[24]
    };
    int nw = is_pinl ? (int)(sizeof(wlist) / sizeof(wlist[0])) : (int)(sizeof(wlist) / sizeof(wlist[0]) - 7);
    for (int k = 0; k < nw; k++) {
        for (int b = 0; b < 32; b++) {
            uint16_t v = wlist[k]->b[b].v;
            if (v < S->n_prim && !seen[v]) { seen[v] = 1; S->prim_order[S->n_prim_ord++] = v; }
        }
    }
    for (int v = 0; v < S->n_prim; v++) {
        if (!seen[v]) { seen[v] = 1; S->prim_order[S->n_prim_ord++] = (uint16_t)v; }
    }
}

static int add_ae_ch_s1_base_rounds(R39Solver *S, const R39Spec *sp, uint32_t include_w_mask,
                                    int r_max, W32 S1_0[22], W32 S1_1[22], W32 CH_0[22], W32 CH_1[22],
                                    uint16_t *init_ad, int *nia) {
    int ok = 1;
    W32 S0_0[22], S0_1[22], MJ_0[22], MJ_1[22];

    /* Concrete AE_14..21 + dAE_13 */
    for (int idx = 13; idx <= 21 && ok; idx++) {
        ok = w32_S0(S, &S->A0[idx-1], &S0_0[idx], init_ad, nia) &&
             w32_S0(S, &S->A1[idx-1], &S0_1[idx], init_ad, nia) &&
             w32_MAJ(S, &S->A0[idx-1], &S->A0[idx-2], &S->A0[idx-3], &MJ_0[idx], init_ad, nia) &&
             w32_MAJ(S, &S->A1[idx-1], &S->A1[idx-2], &S->A1[idx-3], &MJ_1[idx], init_ad, nia);
        if (!ok) break;
        if (idx >= 14) {
            W32 lhs0, rhs0, t20, lhs1, rhs1, t21;
            ok = w32_add2(S, &S0_0[idx], &MJ_0[idx], 0, &t20, init_ad, nia) &&
                 w32_add2(S, &S->E0[idx], &t20, 0, &lhs0, init_ad, nia) &&
                 w32_add2(S, &S->A0[idx-4], &S->A0[idx], 0, &rhs0, init_ad, nia) &&
                 w32_eq(S, &lhs0, &rhs0, init_ad, nia);
            if (!ok) break;
            ok = w32_add2(S, &S0_1[idx], &MJ_1[idx], 0, &t21, init_ad, nia) &&
                 w32_add2(S, &S->E1[idx], &t21, 0, &lhs1, init_ad, nia) &&
                 w32_add2(S, &S->A1[idx-4], &S->A1[idx], 0, &rhs1, init_ad, nia) &&
                 w32_eq(S, &lhs1, &rhs1, init_ad, nia);
            if (!ok) break;
            const int sgn5[5] = { +1, +1, +1, -1, -1 };
            W32 eq0[5] = { S->E0[idx], S0_0[idx], MJ_0[idx], S->A0[idx-4], S->A0[idx] };
            W32 eq1[5] = { S->E1[idx], S0_1[idx], MJ_1[idx], S->A1[idx-4], S->A1[idx] };
            add_conc_eq(S, 5, eq0, sgn5, 0u);
            add_conc_eq(S, 5, eq1, sgn5, 0u);
        } else {
            const W32 *p0[3] = { &S->E0[13], &S0_0[13], &MJ_0[13] };
            const W32 *p1[3] = { &S->E1[13], &S0_1[13], &MJ_1[13] };
            const W32 *n0[1] = { &S->A0[13] }, *n1[1] = { &S->A1[13] };
            ok = emit_diff_eq(S, 3, p0, p1, 1, n0, n1, 0u, init_ad, nia);
        }
    }

    /* Precompute S1/CH for r=9..r_max */
    for (int r = 9; r <= r_max && ok; r++) {
        int idx = r + 4;
        ok = w32_S1(S, &S->E0[idx-1], &S1_0[r], init_ad, nia) &&
             w32_S1(S, &S->E1[idx-1], &S1_1[r], init_ad, nia);
        if (ok && r >= 10) {
            ok = w32_CH(S, &S->E0[idx-1], &S->E0[idx-2], &S->E0[idx-3], &CH_0[r], init_ad, nia) &&
                 w32_CH(S, &S->E1[idx-1], &S->E1[idx-2], &S->E1[idx-3], &CH_1[r], init_ad, nia);
        }
    }
    if (ok) {
        const W32 *p0_9[1] = { &S->E0[13] }, *p1_9[1] = { &S->E1[13] };
        const W32 *n0_9[1] = { &S1_0[9] },    *n1_9[1] = { &S1_1[9] };
        ok = emit_diff_eq(S, 1, p0_9, p1_9, 1, n0_9, n1_9, sp->dW[9], init_ad, nia);
    }
    if (ok) {
        const W32 *p0_10[1] = { &S->E0[14] }, *p1_10[1] = { &S->E1[14] };
        const W32 *n0_10[2] = { &S1_0[10], &CH_0[10] }, *n1_10[2] = { &S1_1[10], &CH_1[10] };
        ok = emit_diff_eq(S, 1, p0_10, p1_10, 2, n0_10, n1_10, sp->dW[10], init_ad, nia);
    }

    for (int r = 11; r <= 17 && ok; r++) {
        int idx = r + 4;
        if ((include_w_mask >> r) & 1u) {
            ok = pin_signed_word(S, sp->xW[r], sp->dW[r], &S->W0[r], &S->W1[r], init_ad, nia);
            if (ok && (r == 11 || r == 12 || r == 16 || r == 17)) {
                uint32_t ds0 = (r==11)?sp->d_s0W11:(r==12)?sp->d_s0W12:(r==16)?sp->d_s0W16:sp->d_s0W17;
                int has0 = (r != 11) || sp->has_ds0_11;
                if (has0) {
                    uint32_t s0x = r39_s0(sp->xW[r]), s0m = 0, s0v = 0;
                    if (!solve_signed_bits(s0x, ds0, &s0m, &s0v)) ok = 0;
                    if (ok) {
                        W32 s0w; ok = w32_s0(S, &S->W0[r], &s0w, init_ad, nia);
                        for (int b = 0; b < 32 && ok; b++) if ((s0m >> b) & 1u)
                            ok = gf2_add_eq_lits(S, 1, &s0w.b[b], (uint8_t)((s0v >> b) & 1u), init_ad, nia);
                    }
                }
                if (ok && (r == 16 || r == 17)) {
                    uint32_t ds1 = (r==16) ? sp->d_s1W16 : sp->d_s1W17;
                    uint32_t s1x = r39_s1(sp->xW[r]), s1m = 0, s1v = 0;
                    if (!solve_signed_bits(s1x, ds1, &s1m, &s1v)) ok = 0;
                    if (ok) {
                        W32 s1w; ok = w32_s1(S, &S->W0[r], &s1w, init_ad, nia);
                        for (int b = 0; b < 32 && ok; b++) if ((s1m >> b) & 1u)
                            ok = gf2_add_eq_lits(S, 1, &s1w.b[b], (uint8_t)((s1v >> b) & 1u), init_ad, nia);
                    }
                }
            }
            if (ok) {
                W32 Kr; w32_const(&Kr, R39_K[r]);
                const W32 *t0[6] = { &S->A0[idx-4], &S->E0[idx-4], &S1_0[r], &CH_0[r], &Kr, &S->W0[r] };
                W32 sum0;
                ok = w32_add_many(S, 6, t0, &sum0, init_ad, nia) && w32_eq(S, &S->E0[idx], &sum0, init_ad, nia);
                if (ok) {
                    if (r == 11) {
                        const W32 *p0[1] = { &S->E0[idx] }, *p1[1] = { &S->E1[idx] };
                        const W32 *n0[2] = { &S1_0[11], &CH_0[11] }, *n1[2] = { &S1_1[11], &CH_1[11] };
                        ok = emit_diff_eq(S, 1, p0, p1, 2, n0, n1, sp->dW[11], init_ad, nia);
                    } else {
                        const W32 *p0[1] = { &S->E0[idx] }, *p1[1] = { &S->E1[idx] };
                        const W32 *n0[4] = { &S->A0[idx-4], &S->E0[idx-4], &S1_0[r], &CH_0[r] };
                        const W32 *n1[4] = { &S->A1[idx-4], &S->E1[idx-4], &S1_1[r], &CH_1[r] };
                        ok = emit_diff_eq(S, 1, p0, p1, 4, n0, n1, sp->dW[r], init_ad, nia);
                    }
                }
                const int sgn6[6] = { +1, -1, -1, -1, -1, -1 };
                W32 ceq0[6] = { S->E0[idx], S->A0[idx-4], S->E0[idx-4], S1_0[r], CH_0[r], S->W0[r] };
                add_conc_eq(S, 6, ceq0, sgn6, R39_K[r]);
            }
        } else {
            if (r == 11) {
                const W32 *p0[1] = { &S->E0[idx] }, *p1[1] = { &S->E1[idx] };
                const W32 *n0[2] = { &S1_0[11], &CH_0[11] }, *n1[2] = { &S1_1[11], &CH_1[11] };
                ok = emit_diff_eq(S, 1, p0, p1, 2, n0, n1, sp->dW[11], init_ad, nia);
            } else {
                const W32 *p0[1] = { &S->E0[idx] }, *p1[1] = { &S->E1[idx] };
                const W32 *n0[4] = { &S->A0[idx-4], &S->E0[idx-4], &S1_0[r], &CH_0[r] };
                const W32 *n1[4] = { &S->A1[idx-4], &S->E1[idx-4], &S1_1[r], &CH_1[r] };
                ok = emit_diff_eq(S, 1, p0, p1, 4, n0, n1, sp->dW[r], init_ad, nia);
            }
        }
    }
    return ok;
}

static int run_solver_cdcl(R39Solver *S, R39Stats *stats, double t0) {
    if (!build_csr(S)) {
        S->status = (S->error_status != R39_STATUS_UNKNOWN) ? S->error_status : R39_STATUS_ALLOC_ERROR;
    } else {
        GM64 act; memset(&act, 0, sizeof(act));
        for (int i = 0; i < S->n_maj; i++) act.w[i >> 6] |= (1ULL << (i & 63));
        DepSet root_conf;
        S->root_rec = 1;
        int rok = prop_all(S, &act, 2, 0, &root_conf);
        S->root_rec = 0;
        if (!rok || S->error_status != R39_STATUS_UNKNOWN) S->status = (S->error_status != R39_STATUS_UNKNOWN) ? S->error_status : R39_STATUS_UNSAT_ROOT;
        else cdcl_solve(S, &act, S->deadline);
    }
    int solved = S->solved;
    if (stats) {
        stats->status = S->status;
        stats->nodes = S->nodes; stats->leaves = S->leaves;
        stats->concsum_prunes = S->concsum_prunes;
        stats->lookahead_forces = S->la_forces;
        stats->elapsed_sec = now_sec() - t0;
    }
    free(S->ecl);
    free(S);
    return solved;
}

int r39_solve_concrete_bridge(const R39Spec *sp, int pin17_mode,
                              uint32_t dA17, uint32_t xA17, uint32_t dE17, uint32_t xE17,
                              uint32_t include_w_mask, uint64_t node_cap, double timeout_sec,
                              R39Witness *out_wit, R39Stats *stats) {
    r39_solver_global_init();
    double t0 = now_sec();
    R39Solver *S = (R39Solver *)calloc(1, sizeof(R39Solver));
    if (!S) { if (stats) { memset(stats, 0, sizeof(*stats)); stats->status = R39_STATUS_ALLOC_ERROR; } return 0; }
    memset(S->val, -1, sizeof(S->val));
    S->sp = sp; S->inc_w_mask = include_w_mask;
    S->out_wit = out_wit; S->node_cap = node_cap;
    S->deadline = (timeout_sec > 0.0) ? (t0 + timeout_sec) : 0.0;

    uint16_t *init_ad = NULL;
    int nia = 0, ok = 1;

    /* Allocate A[10..21] */
    for (int i = 10; i <= 21 && ok; i++) {
        if (i == 10 || i == 11 || i == 14 || i == 15 || i == 21) {
            ok = w32_alloc(S, &S->A0[i]); S->A1[i] = S->A0[i];
        } else if (i == 12) {
            ok = w32_alloc(S, &S->A0[i]); S->A1[i] = S->A0[i];
            if (ok && sp->is_b31) {
                S->A1[i].b[31] = lit_not(S->A0[i].b[31]);
            } else if (ok) {
                ok = gf2_add_eq_lits(S, 1, &S->A0[i].b[30], 0u, init_ad, &nia);
                S->A1[i].b[30] = lit_const(1u);
            }
        } else if (i == 13 || i == 16 || (i >= 18 && i <= 20)) {
            ok = pin_signed_word(S, sp->xA[i], sp->dA[i], &S->A0[i], &S->A1[i], init_ad, &nia);
        } else if (i == 17) {
            if (pin17_mode == R39_PIN17_XD) {
                ok = pin_signed_word(S, xA17, dA17, &S->A0[i], &S->A1[i], init_ad, &nia);
            } else if (pin17_mode == R39_PIN17_DONLY) {
                ok = w32_alloc(S, &S->A0[i]);
                W32 dC; w32_const(&dC, dA17);
                if (ok) ok = w32_add2(S, &S->A0[i], &dC, 0, &S->A1[i], init_ad, &nia);
            } else {
                ok = w32_alloc(S, &S->A0[i]) && w32_alloc(S, &S->A1[i]);
            }
        }
    }
    /* Allocate E[11..21] */
    for (int i = 11; i <= 21 && ok; i++) {
        if (i == 11 || (sp->is_b31 && i == 18)) {
            ok = w32_alloc(S, &S->E0[i]); S->E1[i] = S->E0[i];
        } else if (i == 12) {
            ok = w32_alloc(S, &S->E0[i]); S->E1[i] = S->E0[i];
            if (ok && sp->is_b31) {
                S->E1[i].b[31] = lit_not(S->E0[i].b[31]);
            } else if (ok) {
                ok = gf2_add_eq_lits(S, 1, &S->E0[i].b[30], 0u, init_ad, &nia);
                S->E1[i].b[30] = lit_const(1u);
            }
        } else if ((i >= 13 && i <= 16) || (i >= 18 && i <= 21)) {
            ok = pin_signed_word(S, sp->xE[i], sp->dE[i], &S->E0[i], &S->E1[i], init_ad, &nia);
        } else if (i == 17) {
            if (pin17_mode == R39_PIN17_XD) {
                ok = pin_signed_word(S, xE17, dE17, &S->E0[i], &S->E1[i], init_ad, &nia);
            } else if (pin17_mode == R39_PIN17_DONLY) {
                ok = w32_alloc(S, &S->E0[i]);
                W32 dC; w32_const(&dC, dE17);
                if (ok) ok = w32_add2(S, &S->E0[i], &dC, 0, &S->E1[i], init_ad, &nia);
            } else {
                ok = w32_alloc(S, &S->E0[i]) && w32_alloc(S, &S->E1[i]);
            }
        }
    }

    build_prim_order(S, 0);
    W32 S1_0[22], S1_1[22], CH_0[22], CH_1[22];
    if (ok) ok = add_ae_ch_s1_base_rounds(S, sp, include_w_mask, 18, S1_0, S1_1, CH_0, CH_1, init_ad, &nia);

    if (ok) {
        const W32 *p0[4] = { &S->A0[18], &S->E0[18], &S1_0[18], &CH_0[18] };
        const W32 *p1[4] = { &S->A1[18], &S->E1[18], &S1_1[18], &CH_1[18] };
        ok = emit_diff_eq(S, 4, p0, p1, 0, NULL, NULL, 0u, init_ad, &nia);
    }
    if (ok) {
        W32 mj21_0, mj21_1;
        ok = w32_MAJ(S, &S->A0[21], &S->A0[20], &S->A0[19], &mj21_0, init_ad, &nia) &&
             w32_MAJ(S, &S->A1[21], &S->A1[20], &S->A1[19], &mj21_1, init_ad, &nia);
        if (ok) {
            const W32 *p0[1] = { &mj21_0 }, *p1[1] = { &mj21_1 };
            const W32 *n0[1] = { &S->A0[18] }, *n1[1] = { &S->A1[18] };
            uint32_t rhs18 = sp->is_b31 ? 0x80000000u : 0xc0000000u;
            ok = emit_diff_eq(S, 1, p0, p1, 1, n0, n1, rhs18, init_ad, &nia);
        }
    }
    if (!ok) {
        if (stats) {
            memset(stats, 0, sizeof(*stats));
            stats->status = (S->error_status != R39_STATUS_UNKNOWN) ? S->error_status : R39_STATUS_UNSAT_CONSTRUCTION;
            stats->elapsed_sec = now_sec() - t0;
        }
        free(S->ecl); free(S); return 0;
    }
    return run_solver_cdcl(S, stats, t0);
}

int r39_solve_pinL_freeR(const R39Spec *sp, const R39PinLOpts *opt,
                         uint64_t node_cap, double timeout_sec,
                         R39Witness *out_wit, R39Stats *stats) {
    r39_solver_global_init();
    double t0 = now_sec();
    R39Solver *S = (R39Solver *)calloc(1, sizeof(R39Solver));
    if (!S) { if (stats) { memset(stats, 0, sizeof(*stats)); stats->status = R39_STATUS_ALLOC_ERROR; } return 0; }
    memset(S->val, -1, sizeof(S->val));
    S->sp = sp; S->is_pinl_freer = 1;
    if (opt) S->pinl_opt = *opt;
    S->inc_w_mask = S->pinl_opt.include_w_mask;
    S->out_wit = out_wit; S->node_cap = node_cap;
    S->deadline = (timeout_sec > 0.0) ? (t0 + timeout_sec) : 0.0;

    uint16_t *init_ad = NULL;
    int nia = 0, ok = 1;
    uint32_t dA20_val = sp->is_b31 ? 0xf9fe0000u : 0xfcff0000u;
    uint32_t dA22_val = sp->is_b31 ? 0x80000000u : 0xc0000000u;
    uint32_t dE23_val = sp->is_b31 ? (S->pinl_opt.alt23 ? 0x00100040u : 0xfff00040u)
                                   : (S->pinl_opt.alt23 ? 0x00080020u : 0xfff80020u);
    uint32_t xE23_val = sp->is_b31 ? 0x00100040u : 0x00080020u;
    uint32_t dE24_val = sp->is_b31 ? 0xf9fe0000u : 0xfcff0000u;
    uint32_t xE24_val = sp->is_b31 ? 0x06020000u : 0x03010000u;

    /* Allocate A[10..22] */
    for (int i = 10; i <= 22 && ok; i++) {
        if (i == 10 || i == 11 || i == 14 || i == 15 || i == 21) {
            ok = w32_alloc(S, &S->A0[i]); S->A1[i] = S->A0[i];
        } else if (i == 12) {
            ok = w32_alloc(S, &S->A0[i]); S->A1[i] = S->A0[i];
            if (ok && sp->is_b31) S->A1[i].b[31] = lit_not(S->A0[i].b[31]);
            else if (ok) { ok = gf2_add_eq_lits(S, 1, &S->A0[i].b[30], 0u, init_ad, &nia); S->A1[i].b[30] = lit_const(1u); }
        } else if (i == 13 || i == 16) {
            if (S->pinl_opt.free13_15 && i == 13) ok = w32_alloc(S, &S->A0[i]) && w32_alloc(S, &S->A1[i]);
            else if (S->pinl_opt.free13_15 && i == 16 && S->pinl_opt.hw16_ae_max > 0) ok = w32_alloc(S, &S->A0[i]) && w32_alloc(S, &S->A1[i]);
            else ok = pin_signed_word(S, sp->xA[i], sp->dA[i], &S->A0[i], &S->A1[i], init_ad, &nia);
        } else if (i >= 17 && i <= 19) {
            ok = w32_alloc(S, &S->A0[i]) && w32_alloc(S, &S->A1[i]);
        } else if (i == 20) {
            W32 dC; w32_const(&dC, dA20_val);
            ok = w32_alloc(S, &S->A0[i]) && w32_add2(S, &S->A0[i], &dC, 0, &S->A1[i], init_ad, &nia);
        } else if (i == 22) {
            ok = w32_alloc(S, &S->A0[i]); S->A1[i] = S->A0[i];
            if (ok && sp->is_b31) S->A1[i].b[31] = lit_not(S->A0[i].b[31]);
            else if (ok) { ok = gf2_add_eq_lits(S, 1, &S->A0[i].b[30], 1u, init_ad, &nia); S->A1[i].b[30] = lit_const(0u); }
        }
    }

    /* Allocate E[11..24] */
    for (int i = 11; i <= 24 && ok; i++) {
        if (i == 11 || i == 22 || (i == 18 && S->pinl_opt.de18_zero)) {
            ok = w32_alloc(S, &S->E0[i]); S->E1[i] = S->E0[i];
        } else if (i == 12) {
            ok = w32_alloc(S, &S->E0[i]); S->E1[i] = S->E0[i];
            if (ok && sp->is_b31) S->E1[i].b[31] = lit_not(S->E0[i].b[31]);
            else if (ok) { ok = gf2_add_eq_lits(S, 1, &S->E0[i].b[30], 0u, init_ad, &nia); S->E1[i].b[30] = lit_const(1u); }
        } else if (i >= 13 && i <= 16) {
            if (S->pinl_opt.free13_15 && i <= 15) ok = w32_alloc(S, &S->E0[i]) && w32_alloc(S, &S->E1[i]);
            else if (S->pinl_opt.free13_15 && i == 16 && S->pinl_opt.hw16_ae_max > 0) ok = w32_alloc(S, &S->E0[i]) && w32_alloc(S, &S->E1[i]);
            else ok = pin_signed_word(S, sp->xE[i], sp->dE[i], &S->E0[i], &S->E1[i], init_ad, &nia);
        } else if (i == 23) {
            ok = pin_signed_word(S, xE23_val, dE23_val, &S->E0[i], &S->E1[i], init_ad, &nia);
        } else if (i == 24) {
            ok = pin_signed_word(S, xE24_val, dE24_val, &S->E0[i], &S->E1[i], init_ad, &nia);
        } else if (i == 21 && S->pinl_opt.pin_e21_xd) {
            ok = pin_signed_word(S, S->pinl_opt.xE21, S->pinl_opt.dE21, &S->E0[i], &S->E1[i], init_ad, &nia);
        } else {
            ok = w32_alloc(S, &S->E0[i]) && w32_alloc(S, &S->E1[i]);
        }
    }

    build_prim_order(S, 1);
    W32 S1_0[22], S1_1[22], CH_0[22], CH_1[22];
    if (ok) ok = add_ae_ch_s1_base_rounds(S, sp, S->inc_w_mask, 21, S1_0, S1_1, CH_0, CH_1, init_ad, &nia);

    /* r=18 tail + optional state-0 AE_22 coupling */
    if (ok) {
        const W32 *p0[4] = { &S->A0[18], &S->E0[18], &S1_0[18], &CH_0[18] };
        const W32 *p1[4] = { &S->A1[18], &S->E1[18], &S1_1[18], &CH_1[18] };
        ok = emit_diff_eq(S, 4, p0, p1, 0, NULL, NULL, 0u, init_ad, &nia);
    }
    if (ok) {
        W32 s0_21, mj21_0, mj21_1;
        ok = w32_MAJ(S, &S->A0[21], &S->A0[20], &S->A0[19], &mj21_0, init_ad, &nia) &&
             w32_MAJ(S, &S->A1[21], &S->A1[20], &S->A1[19], &mj21_1, init_ad, &nia);
        if (ok) {
            const W32 *p0[1] = { &mj21_0 }, *p1[1] = { &mj21_1 };
            const W32 *n0[1] = { &S->A0[18] }, *n1[1] = { &S->A1[18] };
            ok = emit_diff_eq(S, 1, p0, p1, 1, n0, n1, dA22_val, init_ad, &nia);
        }
        if (ok && S->pinl_opt.enforce_ae22) {
            W32 t2, lhs, rhs;
            ok = w32_S0(S, &S->A0[21], &s0_21, init_ad, &nia) &&
                 w32_add2(S, &s0_21, &mj21_0, 0, &t2, init_ad, &nia) &&
                 w32_add2(S, &S->E0[22], &t2, 0, &lhs, init_ad, &nia) &&
                 w32_add2(S, &S->A0[18], &S->A0[22], 0, &rhs, init_ad, &nia) &&
                 w32_eq(S, &lhs, &rhs, init_ad, &nia);
            if (ok) {
                const int sgn5[5] = { +1, +1, +1, -1, -1 };
                W32 eq22[5] = { S->E0[22], s0_21, mj21_0, S->A0[18], S->A0[22] };
                add_conc_eq(S, 5, eq22, sgn5, 0u);
            }
        }
    }

    /* r=19: d(A19+E19+CH(E22..20)) == dE23, d(S0(A22)+MAJ(A22..20)+E23 - A19) == 0 */
    W32 s0_22_0, s0_22_1, mj22_0, mj22_1;
    if (ok) {
        const W32 *p0[3] = { &S->A0[19], &S->E0[19], &CH_0[19] };
        const W32 *p1[3] = { &S->A1[19], &S->E1[19], &CH_1[19] };
        ok = emit_diff_eq(S, 3, p0, p1, 0, NULL, NULL, dE23_val, init_ad, &nia);
    }
    if (ok) {
        ok = w32_S0(S, &S->A0[22], &s0_22_0, init_ad, &nia) &&
             w32_S0(S, &S->A1[22], &s0_22_1, init_ad, &nia) &&
             w32_MAJ(S, &S->A0[22], &S->A0[21], &S->A0[20], &mj22_0, init_ad, &nia) &&
             w32_MAJ(S, &S->A1[22], &S->A1[21], &S->A1[20], &mj22_1, init_ad, &nia);
        if (ok) {
            const W32 *p0[3] = { &s0_22_0, &mj22_0, &S->E0[23] };
            const W32 *p1[3] = { &s0_22_1, &mj22_1, &S->E1[23] };
            const W32 *n0[1] = { &S->A0[19] }, *n1[1] = { &S->A1[19] };
            ok = emit_diff_eq(S, 3, p0, p1, 1, n0, n1, 0u, init_ad, &nia);
        }
        if (ok && S->pinl_opt.enforce_a24) {
            W32 A23, t23, sum23;
            ok = w32_add2(S, &s0_22_0, &mj22_0, 0, &t23, init_ad, &nia) &&
                 w32_add2(S, &S->E0[23], &t23, 0, &sum23, init_ad, &nia) &&
                 w32_alloc(S, &A23) &&
                 w32_add2(S, &S->A0[19], &A23, 0, &t23, init_ad, &nia) &&
                 w32_eq(S, &sum23, &t23, init_ad, &nia);
            if (ok) {
                int bit = sp->is_b31 ? 31 : 30;
                ok = gf2_add_xor2(S, A23.b[bit], S->A0[21].b[bit], 0u, init_ad, &nia);
            }
        }
    }

    /* r=20: d(E20 + S1(E23) + CH(E23..21)) == 0; r=21: d(E21 + S1(E24) + CH(E24..22)) == 0 */
    if (ok) {
        const W32 *p0[3] = { &S->E0[20], &S1_0[20], &CH_0[20] };
        const W32 *p1[3] = { &S->E1[20], &S1_1[20], &CH_1[20] };
        ok = emit_diff_eq(S, 3, p0, p1, 0, NULL, NULL, 0u, init_ad, &nia);
    }
    if (ok) {
        const W32 *p0[3] = { &S->E0[21], &S1_0[21], &CH_0[21] };
        const W32 *p1[3] = { &S->E1[21], &S1_1[21], &CH_1[21] };
        ok = emit_diff_eq(S, 3, p0, p1, 0, NULL, NULL, 0u, init_ad, &nia);
    }

    /* Cardinality constraints via Sinz sequential counter (< 0 disables; >= 0 enforces <= k) */
    if (ok && S->pinl_opt.hw17_max >= 0) ok = add_at_most_k_diff(S, &S->E0[21], &S->E1[21], S->pinl_opt.hw17_max, init_ad, &nia);
    if (ok && S->pinl_opt.hw15_max >= 0) ok = add_at_most_k_diff(S, &S->E0[19], &S->E1[19], S->pinl_opt.hw15_max, init_ad, &nia);
    if (ok && S->pinl_opt.hw16_max >= 0) ok = add_at_most_k_diff(S, &S->E0[20], &S->E1[20], S->pinl_opt.hw16_max, init_ad, &nia);
    if (ok && S->pinl_opt.free13_15 && S->pinl_opt.hw16_ae_max >= 0) {
        ok = add_at_most_k_diff(S, &S->A0[16], &S->A1[16], S->pinl_opt.hw16_ae_max, init_ad, &nia) &&
             add_at_most_k_diff(S, &S->E0[16], &S->E1[16], S->pinl_opt.hw16_ae_max, init_ad, &nia) &&
             add_at_most_k_diff(S, &S->A0[17], &S->A1[17], S->pinl_opt.hw16_ae_max, init_ad, &nia) &&
             add_at_most_k_diff(S, &S->E0[17], &S->E1[17], S->pinl_opt.hw16_ae_max, init_ad, &nia);
    }

    if (!ok) {
        if (stats) {
            memset(stats, 0, sizeof(*stats));
            stats->status = (S->error_status != R39_STATUS_UNKNOWN) ? S->error_status : R39_STATUS_UNSAT_CONSTRUCTION;
            stats->elapsed_sec = now_sec() - t0;
        }
        free(S->ecl); free(S); return 0;
    }
    return run_solver_cdcl(S, stats, t0);
}
