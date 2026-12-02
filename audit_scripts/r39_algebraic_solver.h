/*
 * r39_algebraic_solver.h — Custom C Algebraic, Carry-DP, & GF(2) Solver for 39-Step SHA-256 (#3 V3 & b=31)
 *
 * Unifies:
 *   1. Exact 39-step SHA-256 constants, V2 reference witness, & full forward verifiers (V3 b=30 & b=31).
 *   2. 14-round (r=8..21) Gate64 generalized-condition + uint16_t multi-operand signed-carry DP.
 *   3. 50-state uint64_t joint carry-DP & 32-bit inline GF(2) solver (from exp_r39_24h).
 *   4. Full Concrete GF2Sys (4096-var) + Carry-Gate + Multi-Operand Concrete Carry-DP + Lookahead Solver
 *      for unified AE_14..21 + r=9..18 + W_LIN[11,12,16,17] instantiation.
 */
#ifndef R39_ALGEBRAIC_SOLVER_H
#define R39_ALGEBRAIC_SOLVER_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

extern const uint32_t R39_K[24];
extern const uint32_t R39_V2_CV[8];
extern uint32_t R39_V2_A0[26];
extern uint32_t R39_V2_A1[26];
extern uint32_t R39_V2_E0[26];
extern uint32_t R39_V2_E1[26];
extern uint32_t R39_V2_W0[22];
extern uint32_t R39_V2_W1[22];

static inline uint32_t r39_ror32(uint32_t x, int n) {
    return (n == 0) ? x : ((x >> n) | (x << (32 - n)));
}
static inline uint32_t r39_S0(uint32_t x) { return r39_ror32(x, 2) ^ r39_ror32(x, 13) ^ r39_ror32(x, 22); }
static inline uint32_t r39_S1(uint32_t x) { return r39_ror32(x, 6) ^ r39_ror32(x, 11) ^ r39_ror32(x, 25); }
static inline uint32_t r39_s0(uint32_t x) { return r39_ror32(x, 7) ^ r39_ror32(x, 18) ^ (x >> 3); }
static inline uint32_t r39_s1(uint32_t x) { return r39_ror32(x, 17) ^ r39_ror32(x, 19) ^ (x >> 10); }
static inline uint32_t r39_CH(uint32_t e, uint32_t f, uint32_t g) { return g ^ (e & (f ^ g)); }
static inline uint32_t r39_MAJ(uint32_t a, uint32_t b, uint32_t c) { return (a & (b ^ c)) ^ (b & c); }

void r39_solver_global_init(void);

/* ==================== Frontier / Tail / Witness Structs ==================== */
typedef struct {
    int is_b31;
    uint32_t dw11;
    uint32_t dA[26], xA[26]; /* index i in 12..20 */
    uint32_t dE[26], xE[26]; /* index i in 12..21 */
    uint32_t dW[22], xW[22];
    uint32_t d_s0W11, d_s0W12, d_s0W16, d_s1W16, d_s0W17, d_s1W17;
    int has_ds0_11;
} R39Spec;

typedef struct {
    uint32_t A0[26], A1[26]; /* 7..21 (or 25) */
    uint32_t E0[26], E1[26]; /* 11..21 */
    uint32_t W0[22], W1[22]; /* 11..17 extracted */
    uint32_t ds0_11_obs;
} R39Witness;

typedef enum {
    R39_STATUS_UNKNOWN = 0,
    R39_STATUS_SAT = 1,
    R39_STATUS_UNSAT_CONSTRUCTION = 2,
    R39_STATUS_UNSAT_ROOT = 3,
    R39_STATUS_UNSAT_CDCL = 4,
    R39_STATUS_NODE_LIMIT = 5,
    R39_STATUS_TIME_LIMIT = 6,
    R39_STATUS_ALLOC_ERROR = 7,
    R39_STATUS_ENCODING_ERROR = 8,
    R39_STATUS_MODEL_CHECK_FAILED = 9
} R39Status;

static inline int r39_status_is_unsat(R39Status s) {
    return s == R39_STATUS_UNSAT_CONSTRUCTION || s == R39_STATUS_UNSAT_ROOT || s == R39_STATUS_UNSAT_CDCL;
}

const char *r39_status_name(R39Status s);

typedef struct {
    R39Status status;
    uint64_t  nodes;
    uint64_t  leaves;
    uint64_t  concsum_prunes;
    uint64_t  lookahead_forces;
    double    elapsed_sec;
} R39Stats;

void r39_spec_init_v2(R39Spec *sp);
void r39_spec_set_v3(R39Spec *sp,
                     const uint32_t dE13_16[4], uint32_t dA13, uint32_t dA16,
                     const uint32_t xE13_16[4], uint32_t xA13, uint32_t xA16,
                     const uint32_t dA18_20[3], const uint32_t xA18_20[3],
                     const uint32_t dE18_21[4], const uint32_t xE18_21[4]);
void r39_spec_set_b31(R39Spec *sp, uint32_t dw11,
                      const uint32_t dE13_16[4], uint32_t dA13, uint32_t dA16,
                      const uint32_t xE13_16[4], uint32_t xA13, uint32_t xA16,
                      const uint32_t dA18_20[3], const uint32_t xA18_20[3],
                      const uint32_t dE19_21[3], const uint32_t xE19_21[3]);

/* Concrete local-bridge (steps 9..18) verifier matching exp_r39_13a / exp_r39_20l!
 * Note: verifies local AE identities and modular/schedule checks, NOT full 39-step compression from CV.
 * Returns 1 if exact PASS, 0 if FAIL (writes reason to err_buf if non-NULL). */
int r39_verify_witness(const R39Spec *sp, const R39Witness *w, int check_w_lin_mask,
                       char *err_buf, size_t err_cap);

/* ==================== Gate64 GC & Multi-Operand Carry DP ==================== */
#define R39_GC_0   0x1u
#define R39_GC_n   0x2u
#define R39_GC_u   0x4u
#define R39_GC_1   0x8u
#define R39_GC_EQ  0x9u
#define R39_GC_DF  0x6u
#define R39_GC_ANY 0xFu

typedef struct { uint8_t b[32]; } R39WGC;

int r39_prop_modsum_gc(int nt, R39WGC **terms, const int *sgns, uint32_t rhs, int *chg);
int r39_prop_concsum(int nt, uint32_t *fix_m[], uint32_t *fix_v[], const int *sgns,
                     uint32_t rhs, int *chg);

typedef struct {
    R39WGC A[26], E[26], W[22];
    R39WGC S0A[14], MJA[14], S1E[14], CHE[14];
    R39WGC s0W11, s0W12, s0W16, s1W16, s0W17, s1W17;
} R39DiffState;

/* Runs 14-round (r=8..21) Gate64 + exact multi-operand signed-carry DP on spec!
 * Also optionally enforces pinned (dA17,xA17,dE17,xE17) when pin17_xd != 0.
 * Returns 0 on contradiction, 1 if GC+signed-carry consistent. */
int r39_diff_check_spec(const R39Spec *sp, int r_max, int pin17_xd,
                        uint32_t dA17, uint32_t xA17, uint32_t dE17, uint32_t xE17,
                        R39DiffState *out_ds);

/* ==================== True-Joint 50-State Bit-DP & Inline GF(2) ==================== */
int r39_solve_gf2_lin(const uint32_t *ROW, uint32_t u_mask, uint32_t u_val,
                      uint32_t s_mask, uint32_t s_val, uint32_t rnd, uint32_t *out_u);

int r39_run_joint_50state_dp(uint32_t d17, uint32_t rhs1, uint32_t rhs2,
                             const uint8_t s1_opts[32], const uint8_t s2_opts[32],
                             const uint16_t jtbl[32][4], uint8_t out_allow_u[32]);

/* ==================== Concrete Bridge Algebraic Solver ==================== */
/* Modes for (A17, E17) in concrete solve */
#define R39_PIN17_FREE   0
#define R39_PIN17_DONLY  1
#define R39_PIN17_XD     2

/* Bitmask flags for include_W concrete linear enforcement */
#define R39_INC_W11 (1u << 11)
#define R39_INC_W12 (1u << 12)
#define R39_INC_W16 (1u << 16)
#define R39_INC_W17 (1u << 17)
#define R39_INC_W_ALL_V3  (R39_INC_W11 | R39_INC_W12 | R39_INC_W16 | R39_INC_W17)
#define R39_INC_W_ALL_B31 (R39_INC_W12 | R39_INC_W16 | R39_INC_W17)

/* Solves the concrete AE_14..21 + r=9..18 + optional W_LIN[11,12,16,17] local bridge
 * using 4096-var incremental GF2Sys + MAJ carry-gates + multi-term prop_concsum + lookahead.
 * Returns 1 if concrete witness found (verified via r39_verify_witness, stats->status == R39_STATUS_SAT);
 * returns 0 otherwise, with exact termination/error cause stored in stats->status. */
int r39_solve_concrete_bridge(const R39Spec *sp, int pin17_mode,
                              uint32_t dA17, uint32_t xA17, uint32_t dE17, uint32_t xE17,
                              uint32_t include_w_mask, uint64_t node_cap, double timeout_sec,
                              R39Witness *out_wit, R39Stats *stats);

typedef struct {
    int hw17_max;         /* < 0 disables cap; >= 0 enforces hw(E0[21] ^ E1[21]) <= hw17_max */
    int hw15_max;         /* < 0 disables cap; >= 0 enforces hw(E0[19] ^ E1[19]) <= hw15_max */
    int hw16_max;         /* < 0 disables cap; >= 0 enforces hw(E0[20] ^ E1[20]) <= hw16_max */
    int de18_zero;        /* 1 => E1[18] == E0[18], 0 => E[18] free */
    int alt23;            /* 0 => standard dE23, 1 => alt dE23 (+0x00100040 / +0x00080020) */
    int free13_15;        /* 1 => free A[13], E[13..15] (relaxed intermediate) */
    int hw16_ae_max;      /* < 0 (or == 0 when free13_15==0) disabled; >= 0 enforces <= k on A16..E17 if free13_15 */
    int enforce_ae22;     /* 1 => enforce state-0 AE_22 coupling E0[22] and A0[22] */
    int enforce_a24;      /* 1 => compute A0[23] and enforce bit 30/31 equality with A0[21] (dA24==0) */
    int pin_e21_xd;       /* 1 => pin E[21] to (xE21, dE21) while leaving r=18..21 & A17..19/E17..20 free */
    uint32_t dE21, xE21;
    uint32_t include_w_mask; /* R39_INC_W* bitmask for W[11,12,16,17] */
} R39PinLOpts;

int r39_solve_pinL_freeR(const R39Spec *sp, const R39PinLOpts *opt,
                         uint64_t node_cap, double timeout_sec,
                         R39Witness *out_wit, R39Stats *stats);

#ifdef __cplusplus
}
#endif

#endif /* R39_ALGEBRAIC_SOLVER_H */
