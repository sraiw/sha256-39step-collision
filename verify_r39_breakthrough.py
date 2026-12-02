#!/usr/bin/env python3
"""Standalone zero-dependency verifier for the 39-step SHA-256 Dual-Q0 prefix
construction, bit-permuted cache-line packing, and supporting algebraic checks.

Verifies:
  1. End-to-end 39-step SHA-256 SFS collision of the V2 reference pair (CV_V2, MX_V2, MY_V2).
  2. Two concrete real Standard-IV two-block prefix witnesses (M0 -> CV1 = Compress_39(IV, M0) -> (M1, M1'))
     for the |T|=1,504,512 FixedV2 champion spine:
     - Witness 1 (primary class v = 0x0fd4b117)
     - Witness 2 (secondary same-cache-line class v = 0x0fd4f117)
     Both verified via unmodified full-forward SHA-256 (r=0..38 for M0, r=0..17 for M1/M1'):
     W[16]=0xbca1c321, W[17]=0x71e9ba98, exact bit-for-bit A[14..21] & E[16..21]
     (full 8-word step-17 output state A[18..21], E[18..21]) matching V2 in BOTH branches,
     exact dE[11..21], dW[0..17], ds0(W[11]), ds0(W[12]), F8, F9, F10.
  3. Exact finite-domain uniform-marginal rational probabilities via exact split-DP over Z_{2^32}:
     - F8 = 9/128, F9 = 65/4096
     - Champion |v*| = 7,340,032 = 7/4096, |T(v*)| = 1,504,512 = 5,877/16,777,216,
       F10|(v* & b30) = 5,877/28,672, exact product = 3,438,045 / 2^43 = 2^-21.286843.
  4. Exact Bit-Permuted Single-Cache-Line Multi-v Packing (k=4 bits [14,15,21,24],
     k=5 bits [5,14,15,21,24], anchor v_anc = 0x0fd4f117):
     - Bijection self-test of (blk4, slot4, unperm4) and (blk5, slot5, unperm5)
     - Exact Z_{2^32} sum over all reachable v classes confirming:
       k=4 |T_line| = 7,097,140 (exact rational product = 1,037,956,725 / 2^49 = 2^-19.048901,
       4.717x / +2.238 bits vs single v*, 12.00/16 avg active slots)
       k=5 gross |T_line| = 9,506,140 (6.318x / +2.660 bits).
  5. Fixed-carrier counterexample disproving pointwise W[11] tail invariance (W11=0x39a067b1).
  6. Exact 40-step nonlinear (mod 2^32) bijectivity-closure UNSAT proof for both Table 23 masks.
  7. Monster #1 (E12=0x95dfb2a8) Double Bit-Permuted Multi-E[11] verification:
     - Paired real Standard-IV two-block witnesses from ONE M0 -> CV1 = Compress_39(IV, M0)
       sharing identical (W0, W1, W2, W9, W10, W12..W15) yet distinct (W3..W8, W11)
       (E11=0x38226dd0 vs E11=0xe8226d50), BOTH passing F8/F9/F10 and matching V2's
       full step-17 output state in BOTH branches!
     - Bijection self-test of Monster #1 Stage-1 ([14,17,20,22,23]) and Stage-2 ([3,29,30,31]).
  8. Monster #1 Centroid & Monster #2 Nested Bijections, Paired Monster #2 Standard-IV
     Witnesses, and Exact 32-Bit Modular Commutator Classification (b in {29,30,31} & b=31):
     - Bijection self-tests of Monster #1 Centroid nested Stage-1 ([9,19,20,21,22]+14+17)
       and Monster #2 nested Stage-1 ([5,9,14,22,23]+17+18) & Stage-2 ([18,29,30,31]).
     - Paired real Standard-IV two-block witnesses on Monster #2 (E12=0x95dbb2a8,
       E11=0x38266d50 vs 0xe8266d10), verified full-forward r=0..38 on M0 and r=0..17 on M1/M1'.
     - Exhaustive 32-bit modular commutator check proving ONLY b in {29, 30, 31} satisfy
       s1(s0(2^b))==s0(s1(2^b)) and s1(s0(s0(2^b)))^s0(s1(s0(2^b)))==(2<<b mod 2^32),
       plus exact verification of all 5 concrete b=31 schedule equations of [w0].
"""
from collections import defaultdict
from fractions import Fraction
import math
import time

M = 0xFFFFFFFF

IV256 = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)

K39 = (
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5, 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13, 0x650A7354, 0x766A0ABB, 0x81C2C92E,
)

def ror32(x, n):
    x &= M
    return ((x >> n) | ((x << (32 - n)) & M)) & M

def S0(x): return ror32(x, 2) ^ ror32(x, 13) ^ ror32(x, 22)
def S1(x): return ror32(x, 6) ^ ror32(x, 11) ^ ror32(x, 25)
def s0(x): return ror32(x, 7) ^ ror32(x, 18) ^ ((x & M) >> 3)
def s1(x): return ror32(x, 17) ^ ror32(x, 19) ^ ((x & M) >> 10)
def CH(e, f, g): return ((e & f) ^ ((~e & M) & g)) & M
def MAJ(a, b, c): return ((a & b) ^ (a & c) ^ (b & c)) & M

def sha256_r39_trace(cv, w16, nr=39):
    W = [x & M for x in w16]
    for r in range(16, nr):
        W.append((s1(W[r - 2]) + W[r - 7] + s0(W[r - 15]) + W[r - 16]) & M)
    A = [cv[3], cv[2], cv[1], cv[0]]
    E = [cv[7], cv[6], cv[5], cv[4]]
    for r in range(nr):
        t1 = (E[r] + S1(E[r + 3]) + CH(E[r + 3], E[r + 2], E[r + 1]) + K39[r] + W[r]) & M
        t2 = (S0(A[r + 3]) + MAJ(A[r + 3], A[r + 2], A[r + 1])) & M
        E.append((A[r] + t1) & M)
        A.append((t1 + t2) & M)
    return A, E, W

def sha256_r39_compress(cv, w16):
    A, E, _ = sha256_r39_trace(cv, w16, 39)
    out = [A[-1], A[-2], A[-3], A[-4], E[-1], E[-2], E[-3], E[-4]]
    return [(x + y) & M for x, y in zip(cv, out)]

# V2 reference semi-free-start 39-step collision
CV_V2 = [0xaa79ff87, 0x65c5bb49, 0xd0a84bfd, 0x90ccc398, 0xfac64fb6, 0x4ff7998a, 0xb1af5ec5, 0xaa1ed4d5]
MX_V2 = [
    0x8334d670, 0x3813877e, 0xf19d46d5, 0x77556fc4, 0x902f98c7, 0x0500282c, 0xa4235533, 0x9100e365,
    0xa76f5fe2, 0x5eb3226d, 0xdd603088, 0x00a467b3, 0xa95af91e, 0xb06304ad, 0x43660038, 0xd80d950f,
]
DL = [0]*8 + [0x40000000, 0xf7801000, 0xc0000000, 0x0601dcd4, 0xffefe800, 0, 0, 0]
MY_V2 = [(a + b) & M for a, b in zip(MX_V2, DL)]

# Concrete real Standard-IV two-block prefix witnesses on the |T|=1,504,512 FixedV2 champion spine
# Witness 1: primary class v = 0x0fd4b117
M0_HIT1 = [0x20261130, 0x00000138] + [0]*14
CV1_HIT1 = [0x78b45459, 0x2de36f2c, 0x19c2670e, 0xc089c2ee, 0xc707b3bb, 0x21e2d900, 0x075f917c, 0x6cf57f9e]
M1_HIT1 = [
    0xcbf323f7, 0xb7ec0c82, 0xbd124546, 0x4191d8bd, 0x7b8d4e49, 0x5c5c0b9d, 0x37f4731e, 0x5d49ebbf,
    0x29709439, 0x0bda0a61, 0x4259d646, 0x10a067fb, 0x5b69a01f, 0x306524bd, 0xc3662028, 0xd80db51f,
]

# Witness 2: secondary same-cache-line class v = 0x0fd4f117 (live multi-v from IV_SHA256)
M0_HIT2 = [0x20261131, 0x00000330] + [0]*14
CV1_HIT2 = [0x44d02363, 0xffebb01c, 0xb58b24fa, 0x93687feb, 0xe87875eb, 0x4bc3875c, 0x18569d6c, 0xbd97bef2]
M1_HIT2 = [
    0xf84c73a6, 0xb4d72547, 0x3dcf6368, 0x25fa9b19, 0xffce95e5, 0x26b963e3, 0xdfd9465b, 0x8563d54b,
    0x995c6ca4, 0x9f91074d, 0x41e0030f, 0x10a067fb, 0x5b69a01f, 0x306524bd, 0xc3662028, 0xd80db51f,
]

D8, T8 = 0x40000000, 0x087FF000
D9, T9 = 0xF7801000, 0x03010000
D10, T10 = 0xC0000000, 0x087FF000

# Bit-permutation bijections for k=4 (bits [14,15,21,24]) and k=5 (bits [5,14,15,21,24])
MASK4 = (1 << 14) | (1 << 15) | (1 << 21) | (1 << 24)
MASK5 = (1 << 5) | MASK4

def slot4(g):
    return ((g >> 14) & 3) | (((g >> 21) & 1) << 2) | (((g >> 24) & 1) << 3)

def blk4(g):
    return (g & 0x3FFF) | (((g >> 16) & 0x1F) << 14) | (((g >> 22) & 3) << 19) | ((g >> 25) << 21)

def unperm4(b, s):
    return ((b & 0x3FFF) | ((s & 3) << 14) | (((b >> 14) & 0x1F) << 16) |
            (((s >> 2) & 1) << 21) | (((b >> 19) & 3) << 22) | (((s >> 3) & 1) << 24) | ((b >> 21) << 25))

def slot5(g):
    return ((g >> 5) & 1) | (((g >> 14) & 3) << 1) | (((g >> 21) & 1) << 3) | (((g >> 24) & 1) << 4)

def blk5(g):
    return (g & 0x1F) | (((g >> 6) & 0xFF) << 5) | (((g >> 16) & 0x1F) << 13) | (((g >> 22) & 3) << 18) | ((g >> 25) << 20)

def unperm5(b, s):
    return ((b & 0x1F) | ((s & 1) << 5) | (((b >> 5) & 0xFF) << 6) | (((s >> 1) & 3) << 14) |
            (((b >> 13) & 0x1F) << 16) | (((s >> 3) & 1) << 21) | (((b >> 18) & 3) << 22) |
            (((s >> 4) & 1) << 24) | ((b >> 20) << 25))

def count_same_line_unif(dv, bmask):
    """Exact |{x in Z_{2^32} : blk(x + dv) == blk(x)}| for bit-mask bmask."""
    dp0, dp1 = 1, 0
    for b in range(32):
        db = (dv >> b) & 1
        inB = (bmask >> b) & 1
        nd0 = nd1 = 0
        if dp0 and (inB or db == 0):
            nd0 += dp0
            if db: nd1 += dp0
            else:  nd0 += dp0
        if dp1 and (inB or db == 1):
            if db: nd1 += dp1
            else:  nd0 += dp1
            nd1 += dp1
        dp0, dp1 = nd0, nd1
    return dp0 + dp1

# F10(w) = (s0(w + 0xC0000000) - s0(w) == 0x087FF000) depends ONLY on the 14 bits
# M_F10 = 0xCC19E60C = {2,3,9,10,13,14,15,16,19,20,26,27,30,31} (7 in lo16, 7 in hi16):
# because 0x087FF000 = +2^27 + 2^23 - 2^12 and s0(w+0xC0000000)^s0(w) is supported on {12,13,23,24,27,28}.
F10_LO_BITS = (2, 3, 9, 10, 13, 14, 15)
F10_HI_BITS = (16, 19, 20, 26, 27, 30, 31)

def build_f10_lut():
    """Exact 2^14 lookup table for F10 indexed by (lo7, hi7) packed bits of w."""
    lut = [[False] * 128 for _ in range(128)]
    for li in range(128):
        w_lo = 0
        for j, b in enumerate(F10_LO_BITS):
            if (li >> j) & 1: w_lo |= (1 << b)
        for hi in range(128):
            w = w_lo
            for j, b in enumerate(F10_HI_BITS):
                if (hi >> j) & 1: w |= (1 << b)
            lut[li][hi] = (((s0((w + D10) & M) - s0(w)) & M) == T10)
    return lut

def exact_counts_v_and_T(a8, a7, e12, e11, c6, g10, v_target, req_b30, f10_lut):
    """Exact split-DP at bit 16 over all 2^32 values of a2 returning (|v_target & b30|, |T(v_target)|)."""
    # State across bits 0..15: (cc, bv, bw, lo7) -> count
    # where e10 = a2 + c6 (carry cc), v = MAJ - CH (borrow bv), w = g10 - a2 (borrow bw).
    lo_idx_map = {b: j for j, b in enumerate(F10_LO_BITS)}
    hi_idx_map = {b: j for j, b in enumerate(F10_HI_BITS)}

    dp_lo = {(0, 0, 0, 0): 1}
    for b in range(16):
        ndp = defaultdict(int)
        a8b = (a8 >> b) & 1; a7b = (a7 >> b) & 1
        e12b = (e12 >> b) & 1; e11b = (e11 >> b) & 1
        c6b = (c6 >> b) & 1; g10b = (g10 >> b) & 1; vb = (v_target >> b) & 1
        lbit = (1 << lo_idx_map[b]) if b in lo_idx_map else 0
        for (cc, bv, bw, lo7), cnt in dp_lo.items():
            for a2b in (0, 1):
                sc = a2b + c6b + cc; e10b = sc & 1; ncc = sc >> 1
                mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b)
                chb = (e12b & e11b) ^ ((1 ^ e12b) & e10b)
                diff = mb - chb - bv
                if (diff & 1) != vb:
                    continue
                nbv = 1 if diff < 0 else 0
                wd = g10b - a2b - bw
                wb = wd & 1; nbw = 1 if wd < 0 else 0
                nlo7 = lo7 | lbit if wb else lo7
                ndp[(ncc, nbv, nbw, nlo7)] += cnt
        dp_lo = ndp

    # Group low-half counts by bridge state (cc16, bv16, bw16)
    lo_by_bridge = defaultdict(lambda: defaultdict(int))
    for (cc, bv, bw, lo7), cnt in dp_lo.items():
        lo_by_bridge[(cc, bv, bw)][lo7] += cnt

    tot_v = 0
    tot_T = 0
    for bridge, lo_hist in lo_by_bridge.items():
        cc0, bv0, bw0 = bridge
        dp_hi = {(cc0, bv0, bw0, 0): 1}
        for b in range(16, 32):
            ndp = defaultdict(int)
            a8b = (a8 >> b) & 1; a7b = (a7 >> b) & 1
            e12b = (e12 >> b) & 1; e11b = (e11 >> b) & 1
            c6b = (c6 >> b) & 1; g10b = (g10 >> b) & 1; vb = (v_target >> b) & 1
            hbit = (1 << hi_idx_map[b]) if b in hi_idx_map else 0
            for (cc, bv, bw, hi7), cnt in dp_hi.items():
                for a2b in (0, 1):
                    sc = a2b + c6b + cc; e10b = sc & 1; ncc = sc >> 1
                    if b == 30 and e10b != req_b30:
                        continue
                    mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b)
                    chb = (e12b & e11b) ^ ((1 ^ e12b) & e10b)
                    diff = mb - chb - bv
                    if (diff & 1) != vb:
                        continue
                    nbv = 1 if diff < 0 else 0
                    wd = g10b - a2b - bw
                    wb = wd & 1; nbw = 1 if wd < 0 else 0
                    nhi7 = hi7 | hbit if wb else hi7
                    ndp[(ncc, nbv, nbw, nhi7)] += cnt
            dp_hi = ndp
        hi_hist = defaultdict(int)
        for (_, _, _, hi7), cnt in dp_hi.items():
            hi_hist[hi7] += cnt
        tot_lo = sum(lo_hist.values())
        tot_hi = sum(hi_hist.values())
        tot_v += tot_lo * tot_hi
        for li, lc in lo_hist.items():
            row = f10_lut[li]
            for hi, hc in hi_hist.items():
                if row[hi]:
                    tot_T += lc * hc
    return tot_v, tot_T

def main():
    t0 = time.time()
    print("=== [1] V2 REFERENCE 39-STEP SFS COLLISION CHECK ===")
    h0 = sha256_r39_compress(CV_V2, MX_V2)
    h1 = sha256_r39_compress(CV_V2, MY_V2)
    assert h0 == h1 and MX_V2 != MY_V2, "V2 reference collision failed!"
    Av0, Ev0, Wv0 = sha256_r39_trace(CV_V2, MX_V2, 39)
    Av1, Ev1, Wv1 = sha256_r39_trace(CV_V2, MY_V2, 39)
    print(f"  PASS: sha256_r39(CV_V2, MX_V2) == sha256_r39(CV_V2, MY_V2) = {''.join(f'{x:08x}' for x in h0)}")

    print("\n=== [2] TWO REAL STANDARD-IV TWO-BLOCK PREFIX WITNESSES (|T|=1,504,512 CHAMPION) ===")
    witnesses = [
        ("Primary   v=0x0fd4b117", M0_HIT1, CV1_HIT1, M1_HIT1, 0x0FD4B117),
        ("Secondary v=0x0fd4f117", M0_HIT2, CV1_HIT2, M1_HIT2, 0x0FD4F117),
    ]
    champ_consts = None
    for label, M0, CV1, M1, v_exp in witnesses:
        assert sha256_r39_compress(IV256, M0) == CV1, f"{label}: CV1 != Compress_39(IV256, M0)"
        M1p = [(a + b) & M for a, b in zip(M1, DL)]
        Ah0, Eh0, Wh0 = sha256_r39_trace(CV1, M1, 18)
        Ah1, Eh1, Wh1 = sha256_r39_trace(CV1, M1p, 18)
        assert Wh0[16] == 0xBCA1C321 and Wh0[17] == 0x71E9BA98
        assert Ah0[14:22] == Av0[14:22] and Ah1[14:22] == Av1[14:22]
        assert Eh0[16:22] == Ev0[16:22] and Eh1[16:22] == Ev1[16:22]
        assert [((Eh1[i] - Eh0[i]) & M) for i in range(11, 22)] == [((Ev1[i] - Ev0[i]) & M) for i in range(11, 22)]
        assert [((Wh1[r] - Wh0[r]) & M) for r in range(18)] == [((Wv1[r] - Wv0[r]) & M) for r in range(18)]
        assert ((s0(Wh1[11]) - s0(Wh0[11])) & M) == ((s0(Wv1[11]) - s0(Wv0[11])) & M)
        assert ((s0(Wh1[12]) - s0(Wh0[12])) & M) == ((s0(Wv1[12]) - s0(Wv0[12])) & M)
        assert ((s0((Wh0[8] + D8) & M) - s0(Wh0[8])) & M) == T8
        assert ((s0((Wh0[9] + D9) & M) - s0(Wh0[9])) & M) == T9
        assert ((s0((Wh0[10] + D10) & M) - s0(Wh0[10])) & M) == T10
        c6 = (Ah0[10] - S0(Ah0[9]) - MAJ(Ah0[9], Ah0[8], Ah0[7])) & M
        v_obs = (MAJ(Ah0[8], Ah0[7], Ah0[6]) - CH(Eh0[12], Eh0[11], (Ah0[6] + c6) & M)) & M
        assert v_obs == v_exp
        g10 = (Eh0[14] - Ah0[10] - c6 - S1(Eh0[13]) - CH(Eh0[13], Eh0[12], Eh0[11]) - K39[10]) & M
        champ_consts = (Ah0[8], Ah0[7], Eh0[12], Eh0[11], c6, g10, (Eh0[11] >> 30) & 1)
        print(f"  PASS [{label}]: CV1==Compress_39(IV,M0), W16/W17, A[14..21]&E[16..21]==V2 in both branches, F8/F9/F10 exact!")

    print("\n=== [3] EXACT UNIFORM-MARGINAL RATIONAL PROBABILITIES (|T|=1,504,512 CHAMPION) ===")
    def enum_mask(mask, D, T):
        bits = [b for b in range(32) if (mask >> b) & 1]
        ok = 0
        for idx in range(1 << len(bits)):
            w = 0
            for j, b in enumerate(bits):
                if (idx >> j) & 1: w |= (1 << b)
            if ((s0((w + D) & M) - s0(w)) & M) == T:
                ok += 1
        return Fraction(ok, 1 << len(bits))

    p_f8 = enum_mask(0xCC19E60C, D8, T8)
    p_f9 = enum_mask(0xF9983C0F, D9, T9)
    assert p_f8 == Fraction(9, 128), f"F8={p_f8}"
    assert p_f9 == Fraction(65, 4096), f"F9={p_f9}"

    f10_lut = build_f10_lut()
    a8, a7, e12, e11, c6, g10, req_b30 = champ_consts
    assert (a8, a7, e12, e11, c6, g10, req_b30) == (
        0x1C3F9B5A, 0x3717942D, 0x91DF32A8, 0x2862ED10, 0x8491CEF1, 0x7CC1CC2B, 0
    )
    cnt_v, cnt_T = exact_counts_v_and_T(a8, a7, e12, e11, c6, g10, 0x0FD4B117, req_b30, f10_lut)
    p_v = Fraction(cnt_v, 1 << 32)
    p_T = Fraction(cnt_T, 1 << 32)
    p_f10_v = Fraction(cnt_T, cnt_v)
    prod = p_f8 * p_f9 * p_T
    assert cnt_v == 7340032 and p_v == Fraction(7, 4096)
    assert cnt_T == 1504512 and p_T == Fraction(5877, 16777216)
    assert p_f10_v == Fraction(5877, 28672)
    assert prod == Fraction(3438045, 1 << 43)
    print(f"  PASS: P(F8) = {p_f8} (2^{math.log2(float(p_f8)):.6f})")
    print(f"  PASS: P(F9) = {p_f9} (2^{math.log2(float(p_f9)):.6f})")
    print(f"  PASS: P(v=v* & b30) = {p_v} = {cnt_v:,}/2^32 (2^{math.log2(float(p_v)):.6f})")
    print(f"  PASS: P(a2 in T) = {p_T} = {cnt_T:,}/2^32 (2^{math.log2(float(p_T)):.6f})")
    print(f"  PASS: P(F10 | v=v* & b30) = {p_f10_v} (2^{math.log2(float(p_f10_v)):.6f})")
    print(f"  PASS: Exact single-bucket product = {prod.numerator:,}/2^43 (2^{math.log2(float(prod)):.6f})")

    print("\n=== [4] BIT-PERMUTED CACHE-LINE PACKING: BIJECTIONS & EXACT |T_line| ===")
    for i in range(10000):
        g = (i * 2654435761) & M
        assert unperm4(blk4(g), slot4(g)) == g and unperm5(blk5(g), slot5(g)) == g
    V_ANC = 0x0FD4F117
    bits5 = (5, 14, 15, 21, 24)
    seen = set()
    t_line4_num = 0
    t_line5_num = 0
    n_act4 = 0
    for m in range(243):
        t = m; dv = 0
        for b in bits5:
            d = (t % 3) - 1; t //= 3
            if d == 1: dv = (dv + (1 << b)) & M
            elif d == -1: dv = (dv - (1 << b)) & M
        v = (V_ANC + dv) & M
        if v in seen:
            continue
        seen.add(v)
        sl4 = count_same_line_unif(dv, MASK4)
        sl5 = count_same_line_unif(dv, MASK5)
        if sl4 == 0 and sl5 == 0:
            continue
        _, tv = exact_counts_v_and_T(a8, a7, e12, e11, c6, g10, v, req_b30, f10_lut)
        if tv > 0:
            if sl4 > 0:
                t_line4_num += tv * sl4
                n_act4 += 1
            if sl5 > 0:
                t_line5_num += tv * sl5
    t_line4 = Fraction(t_line4_num, 1 << 32)
    t_line5 = Fraction(t_line5_num, 1 << 32)
    assert t_line4 == 7097140, f"Expected k=4 |T_line|=7097140, got {t_line4}"
    assert t_line5 == 9506140, f"Expected k=5 gross |T_line|=9506140, got {t_line5}"
    prod_k4 = p_f8 * p_f9 * Fraction(int(t_line4), 1 << 32)
    assert prod_k4 == Fraction(1037956725, 1 << 49)
    print(f"  PASS: k=4/k=5 bit-permutation bijections verified on 10,000 test words.")
    print(f"  PASS: k=4 ([14,15,21,24]) exact |T_line| = {int(t_line4):,} ({int(t_line4)/cnt_T:.3f}x, +{math.log2(int(t_line4)/cnt_T):.3f}b, {n_act4} classes)")
    print(f"  PASS: k=4 exact uniform product = {prod_k4.numerator:,}/2^49 (2^{math.log2(float(prod_k4)):.6f})")
    print(f"  PASS: k=5 ([5,14,15,21,24]) exact gross |T_line| = {int(t_line5):,} ({int(t_line5)/cnt_T:.3f}x, +{math.log2(int(t_line5)/cnt_T):.3f}b)")

    print("\n=== [5] FIXED-CARRIER W[11] POINTWISE NON-INVARIANCE COUNTEREXAMPLE ===")
    def run_tail_from_24(w0_24, w1_24):
        W0 = list(w0_24); W1 = list(w1_24)
        a0,b0,c0,d0 = Av0[27],Av0[26],Av0[25],Av0[24]
        e0,f0,g0,h0 = Ev0[27],Ev0[26],Ev0[25],Ev0[24]
        a1,b1,c1,d1 = Av1[27],Av1[26],Av1[25],Av1[24]
        e1,f1,g1,h1 = Ev1[27],Ev1[26],Ev1[25],Ev1[24]
        for r in range(24, 39):
            W0.append((s1(W0[r-2]) + W0[r-7] + s0(W0[r-15]) + W0[r-16]) & M)
            W1.append((s1(W1[r-2]) + W1[r-7] + s0(W1[r-15]) + W1[r-16]) & M)
            t1 = (h0 + S1(e0) + CH(e0,f0,g0) + K39[r] + W0[r]) & M
            t2 = (S0(a0) + MAJ(a0,b0,c0)) & M
            h0,g0,f0,e0,d0,c0,b0,a0 = g0,f0,e0,(d0+t1)&M,c0,b0,a0,(t1+t2)&M
            t1 = (h1 + S1(e1) + CH(e1,f1,g1) + K39[r] + W1[r]) & M
            t2 = (S0(a1) + MAJ(a1,b1,c1)) & M
            h1,g1,f1,e1,d1,c1,b1,a1 = g1,f1,e1,(d1+t1)&M,c1,b1,a1,(t1+t2)&M
        return (a0,b0,c0,d0,e0,f0,g0,h0) == (a1,b1,c1,d1,e1,f1,g1,h1)
    assert run_tail_from_24(Wv0[:24], Wv1[:24]) is True
    w0_alt = list(Wv0[:24]); w1_alt = list(Wv1[:24])
    w0_alt[11] = 0x39A067B1; w1_alt[11] = (0x39A067B1 + DL[11]) & M
    assert ((s0(w1_alt[11]) - s0(w0_alt[11])) & M) == ((s0(Wv1[11]) - s0(Wv0[11])) & M)
    assert run_tail_from_24(w0_alt, w1_alt) is False
    print("  PASS: Fixed carrier collides with W[11]=0x00a467b3, fails with W[11]=0x39a067b1 (same ds0(W[11]))")

    print("\n=== [6] 40-STEP NONLINEAR (MOD 2^32) BIJECTIVITY-CLOSURE UNSAT (NONZERO DIFF) ===")
    def gf2_rank(cols):
        piv = {}
        for x in cols:
            while x:
                hb = x.bit_length() - 1
                if hb in piv: x ^= piv[hb]
                else: piv[hb] = x; break
        return len(piv)
    assert gf2_rank([s0(1 << b) for b in range(32)]) == 32
    assert gf2_rank([s1(1 << b) for b in range(32)]) == 32
    def closure_all_zero(R, zeros):
        z = set(zeros)
        changed = True
        while changed:
            changed = False
            for r in range(16, R):
                tup = (r, r - 2, r - 7, r - 15, r - 16)
                missing = [i for i in tup if i not in z]
                if len(missing) == 1:
                    z.add(missing[0]); changed = True
        return len(z) == R
    z_t23_40 = [0,1,2,3,4,5,6,7, 13,14,15, 18,19,20,21,22,23, 25, 27,28,29,30,31,32,33,34,35,36,37,38,39]
    z_sh1_40 = [0,1,2,3,4,5,6,7,8, 14,15,16, 19,20,21,22,23,24, 26, 28,29,30,31,32,33,34,35,36,37,38,39]
    assert closure_all_zero(40, z_t23_40) and closure_all_zero(40, z_sh1_40)
    print("  PASS: Both 40-step masks force dW[0..39]=0 mod 2^32 (contradicts nonzero differential).")

    print("\n=== [7] MONSTER #1 (E12=0x95dfb2a8) DOUBLE-PERM MULTI-E[11] PAIRED STANDARD-IV WITNESSES ===")
    def slot_m1_s1(g):
        return ((g >> 14) & 1) | (((g >> 17) & 1) << 1) | (((g >> 20) & 1) << 2) | (((g >> 22) & 3) << 3)
    def blk_m1_s1(g):
        return (g & 0x3FFF) | (((g >> 15) & 3) << 14) | (((g >> 18) & 3) << 16) | (((g >> 21) & 1) << 18) | ((g >> 24) << 19)
    def unperm_m1_s1(b, s):
        return ((b & 0x3FFF) | ((s & 1) << 14) | (((b >> 14) & 3) << 15) | (((s >> 1) & 1) << 17) |
                (((b >> 16) & 3) << 18) | (((s >> 2) & 1) << 20) | (((b >> 18) & 1) << 21) |
                (((s >> 3) & 3) << 22) | ((b >> 19) << 24))
    def slot_m1_s2(g): return ((g >> 3) & 1) | ((g >> 29) << 1)
    def blk_m1_s2(g): return (g & 7) | (((g >> 4) & 0x01FFFFFF) << 3)
    def unperm_m1_s2(b, s): return (b & 7) | ((s & 1) << 3) | (((b >> 3) & 0x01FFFFFF) << 4) | ((s >> 1) << 29)
    for i in range(10000):
        g = (i * 2654435761) & M
        assert unperm_m1_s1(blk_m1_s1(g), slot_m1_s1(g)) == g
        assert unperm_m1_s2(blk_m1_s2(g), slot_m1_s2(g)) == g

    M0_M1 = [0x20261201, 0x00000228] + [0]*14
    CV1_M1 = [0xd0245d82, 0x153538cb, 0x1a886595, 0x8634cc1d, 0x7c205fe4, 0x06100854, 0xe4635f92, 0x07c0f0ac]
    M1_M1A = [
        0xb792c1d0, 0x8aab6504, 0x34eed201, 0xefacf666, 0xf18be5c2, 0x1b6cd123, 0x6f1d7919, 0x4e4504f2,
        0x02d38430, 0x6fec483a, 0xcaaff64b, 0x00e0673b, 0x5769201f, 0x306524bd, 0xc3662028, 0xd80db51f,
    ]
    M1_M1B = [
        0xb792c1d0, 0x8aab6504, 0x34eed201, 0x9facf5e6, 0x90e5a92c, 0x5f6ac39e, 0x4fe6b863, 0x5d0ac4e8,
        0x9619436a, 0x6fec483a, 0xcaaff64b, 0x50e067bb, 0x5769201f, 0x306524bd, 0xc3662028, 0xd80db51f,
    ]
    assert sha256_r39_compress(IV256, M0_M1) == CV1_M1
    assert M1_M1A[:3] == M1_M1B[:3] and M1_M1A[9:11] == M1_M1B[9:11] and M1_M1A[12:] == M1_M1B[12:]
    assert M1_M1A[11] != M1_M1B[11] and M1_M1A[8] != M1_M1B[8]
    for tag, M1_cur, e11_exp in [("Sibling A (E11=0x38226dd0)", M1_M1A, 0x38226DD0),
                                 ("Sibling B (E11=0xe8226d50)", M1_M1B, 0xE8226D50)]:
        M1p = [(a + b) & M for a, b in zip(M1_cur, DL)]
        Am0, Em0, Wm0 = sha256_r39_trace(CV1_M1, M1_cur, 18)
        Am1, Em1, Wm1 = sha256_r39_trace(CV1_M1, M1p, 18)
        assert Em0[12] == 0x95DFB2A8 and Em0[11] == e11_exp
        assert Wm0[16] == 0xBCA1C321 and Wm0[17] == 0x71E9BA98
        assert Am0[14:22] == Av0[14:22] and Am1[14:22] == Av1[14:22]
        assert Em0[16:22] == Ev0[16:22] and Em1[16:22] == Ev1[16:22]
        assert ((s0(Wm1[11]) - s0(Wm0[11])) & M) == ((s0(Wv1[11]) - s0(Wv0[11])) & M)
        assert ((s0(Wm1[12]) - s0(Wm0[12])) & M) == ((s0(Wv1[12]) - s0(Wv0[12])) & M)
        assert ((s0((Wm0[8] + D8) & M) - s0(Wm0[8])) & M) == T8
        assert ((s0((Wm0[9] + D9) & M) - s0(Wm0[9])) & M) == T9
        assert ((s0((Wm0[10] + D10) & M) - s0(Wm0[10])) & M) == T10
        print(f"  PASS [{tag}]: Shared (M0, CV1, W0..W2, W9..W10, W12..W15), distinct W3..W8/W11, V2 step-17 EXACT!")
    print("  PASS: Monster #1 Stage-1 ([14,17,20,22,23]) & Stage-2 ([3,29,30,31]) bijections verified.")

    print("\n=== [8] CENTROID & MONSTER #2 BIJECTIONS, PAIRED M2 WITNESSES, AND b=31 COMMUTATOR ===")
    def perm_m1_c7(g):
        lo7 = ((g >> 9) & 1) | (((g >> 19) & 15) << 1) | (((g >> 14) & 1) << 5) | (((g >> 17) & 1) << 6)
        top25 = (g & 0x1FF) | (((g >> 10) & 15) << 9) | (((g >> 15) & 3) << 13) | (((g >> 18) & 1) << 15) | ((g >> 23) << 16)
        return (top25 << 7) | lo7
    def unperm_m1_c7(idx):
        lo, t = idx & 0x7F, idx >> 7
        return ((t & 0x1FF) | ((lo & 1) << 9) | (((t >> 9) & 15) << 10) | (((lo >> 5) & 1) << 14) |
                (((t >> 13) & 3) << 15) | (((lo >> 6) & 1) << 17) | (((t >> 15) & 1) << 18) |
                (((lo >> 1) & 15) << 19) | ((t >> 16) << 23))
    def perm_m2_s1(g):
        lo7 = ((g >> 5) & 1) | (((g >> 9) & 1) << 1) | (((g >> 14) & 1) << 2) | (((g >> 22) & 3) << 3) | (((g >> 17) & 3) << 5)
        top25 = (g & 0x1F) | (((g >> 6) & 7) << 5) | (((g >> 10) & 15) << 8) | (((g >> 15) & 3) << 12) | (((g >> 19) & 7) << 14) | ((g >> 24) << 17)
        return (top25 << 7) | lo7
    def unperm_m2_s1(idx):
        lo, t = idx & 0x7F, idx >> 7
        return ((t & 0x1F) | ((lo & 1) << 5) | (((t >> 5) & 7) << 6) | (((lo >> 1) & 1) << 9) |
                (((t >> 8) & 15) << 10) | (((lo >> 2) & 1) << 14) | (((t >> 12) & 3) << 15) |
                (((lo >> 5) & 3) << 17) | (((t >> 14) & 7) << 19) | (((lo >> 3) & 3) << 22) | ((t >> 17) << 24))
    def slot_m2_s2(g): return ((g >> 18) & 1) | ((g >> 29) << 1)
    def blk_m2_s2(g): return (g & 0x3FFFF) | (((g >> 19) & 0x3FF) << 18)
    def unperm_m2_s2(b, s): return (b & 0x3FFFF) | ((s & 1) << 18) | (((b >> 18) & 0x3FF) << 19) | ((s >> 1) << 29)
    def perm_m1_c7_opt(g):
        lo7 = (((g >> 19) & 1) | (((g >> 22) & 1) << 1) | (((g >> 9) & 1) << 2) |
               (((g >> 20) & 3) << 3) | (((g >> 14) & 1) << 5) | (((g >> 17) & 1) << 6))
        top25 = (g & 0x1FF) | (((g >> 10) & 15) << 9) | (((g >> 15) & 3) << 13) | (((g >> 18) & 1) << 15) | ((g >> 23) << 16)
        return (top25 << 7) | lo7
    def unperm_m1_c7_opt(idx):
        lo, t = idx & 0x7F, idx >> 7
        return ((t & 0x1FF) | (((lo >> 2) & 1) << 9) | (((t >> 9) & 15) << 10) | (((lo >> 5) & 1) << 14) |
                (((t >> 13) & 3) << 15) | (((lo >> 6) & 1) << 17) | (((t >> 15) & 1) << 18) |
                ((lo & 1) << 19) | (((lo >> 3) & 3) << 20) | (((lo >> 1) & 1) << 22) | ((t >> 16) << 23))
    def perm_m2_s2_c30(g):
        lo5 = ((g >> 3) & 1) | (((g >> 18) & 1) << 1) | ((g >> 29) << 2)
        top27 = (g & 7) | (((g >> 4) & 0x3FFF) << 3) | (((g >> 19) & 0x3FF) << 17)
        return (top27 << 5) | lo5
    def unperm_m2_s2_c30(idx):
        lo, t = idx & 31, idx >> 5
        return ((t & 7) | ((lo & 1) << 3) | (((t >> 3) & 0x3FFF) << 4) |
                (((lo >> 1) & 1) << 18) | (((t >> 17) & 0x3FF) << 19) | ((lo >> 2) << 29))
    for i in range(10000):
        g = (i * 2654435761) & M
        assert unperm_m1_c7(perm_m1_c7(g)) == g
        assert unperm_m1_c7_opt(perm_m1_c7_opt(g)) == g
        assert unperm_m2_s1(perm_m2_s1(g)) == g
        assert unperm_m2_s2(blk_m2_s2(g), slot_m2_s2(g)) == g
        assert unperm_m2_s2_c30(perm_m2_s2_c30(g)) == g
    print("  PASS: All 9 bit-permutation bijections verified (incl. M1 [19,22,9,20,21]+14+17 & M2 S2 [3,18,29,30,31]).")

    M0_M2 = [0x20261220, 0x000001e2] + [0]*14
    CV1_M2 = [0xa62d94e5, 0x128d251b, 0xc3d341ff, 0x7da194da, 0x7dbd0b76, 0x9bbe797c, 0xdc757fe0, 0x91a69ce9]
    M1_M2A = [
        0xdb60b59b, 0xc8a3a721, 0x44e0cf67, 0xf426e94a, 0x1b8b5982, 0x2c01dc0c, 0x1b10dbb6, 0x964e6a07,
        0xae3b1f7b, 0x59d22bad, 0x475ff5c3, 0x00e067bb, 0x576d201f, 0x306524bd, 0xc3662028, 0xd80db51f,
    ]
    M1_M2B = [
        0xdb60b59b, 0xc8a3a721, 0x44e0cf67, 0xa426e90a, 0x06c2bafd, 0xc1872541, 0xbdc75ebe, 0xd718ea3f,
        0xa381c122, 0x59d22bad, 0x475ff5c3, 0x50e067fb, 0x576d201f, 0x306524bd, 0xc3662028, 0xd80db51f,
    ]
    assert sha256_r39_compress(IV256, M0_M2) == CV1_M2
    assert M1_M2A[:3] == M1_M2B[:3] and M1_M2A[9:11] == M1_M2B[9:11] and M1_M2A[12:] == M1_M2B[12:]
    assert M1_M2A[11] != M1_M2B[11] and M1_M2A[8] != M1_M2B[8]
    for tag, M1_cur, e11_exp in [("M2 Sibling A (E11=0x38266d50)", M1_M2A, 0x38266D50),
                                 ("M2 Sibling B (E11=0xe8266d10)", M1_M2B, 0xE8266D10)]:
        M1p = [(a + b) & M for a, b in zip(M1_cur, DL)]
        Am0, Em0, Wm0 = sha256_r39_trace(CV1_M2, M1_cur, 18)
        Am1, Em1, Wm1 = sha256_r39_trace(CV1_M2, M1p, 18)
        assert Em0[12] == 0x95DBB2A8 and Em0[11] == e11_exp
        assert Wm0[16] == 0xBCA1C321 and Wm0[17] == 0x71E9BA98
        assert Am0[14:22] == Av0[14:22] and Am1[14:22] == Av1[14:22]
        assert Em0[16:22] == Ev0[16:22] and Em1[16:22] == Ev1[16:22]
        assert ((s0(Wm1[11]) - s0(Wm0[11])) & M) == ((s0(Wv1[11]) - s0(Wv0[11])) & M)
        assert ((s0(Wm1[12]) - s0(Wm0[12])) & M) == ((s0(Wv1[12]) - s0(Wv0[12])) & M)
        assert ((s0((Wm0[8] + D8) & M) - s0(Wm0[8])) & M) == T8
        assert ((s0((Wm0[9] + D9) & M) - s0(Wm0[9])) & M) == T9
        assert ((s0((Wm0[10] + D10) & M) - s0(Wm0[10])) & M) == T10
        print(f"  PASS [{tag}]: Shared (M0, CV1, W0..W2, W9..W10, W12..W15), distinct W3..W8/W11, V2 step-17 EXACT!")

    # Exact 32-bit modular commutator classification + concrete b=31 [w0] schedule verification
    comm_bits = []
    for b in range(32):
        x = 1 << b
        c1 = s1(s0(x)) ^ s0(s1(x))
        c2 = s1(s0(s0(x))) ^ s0(s1(s0(x)))
        tgt2 = (1 << (b + 1)) if b < 31 else 0
        if c1 == 0 and c2 == tgt2:
            comm_bits.append(b)
    assert comm_bits == [29, 30, 31], f"Unexpected commutator bits: {comm_bits}"
    b31_D8, b31_T8 = 0x80000000, 0x10FFE000
    b31_D9, b31_T9 = 0xEF002000, 0x06020000
    b31_D11, b31_D12 = 0x0C03B558, 0xFFDFD000
    w12_0, w16_0, w17_0 = 0xA1224C2A, 0x7701C203, 0x5D4B2DE3
    assert ((s0((w16_0 + b31_D9) & M) - s0(w16_0)) & M) == ((-b31_T9) & M)
    assert ((s1((w16_0 + b31_D9) & M) - s1(w16_0)) & M) == ((-b31_D11) & M)
    assert ((s0((w12_0 + b31_D12) & M) - s0(w12_0)) & M) == ((-b31_D11) & M)
    assert ((s0((w17_0 + b31_D8) & M) - s0(w17_0)) & M) == b31_T8
    assert ((s1((w17_0 + b31_D8) & M) - s1(w17_0)) & M) == ((-b31_D12) & M)
    print(f"  PASS: Exact 32-bit commutator holds ONLY for b in {comm_bits}; concrete b=31 [w0] 5 schedule eqs EXACT!")

    # Exact Multi-E12 gamma_9 separation (Monster #1 vs Monster #2) & V2 bit-31 wraparound census
    Am1_tr, Em1_tr, _ = sha256_r39_trace(CV1_M1, M1_M1A, 18)
    Am2_tr, Em2_tr, _ = sha256_r39_trace(CV1_M2, M1_M2A, 18)
    g9_m1 = (Em1_tr[13] - 2 * Am1_tr[9] - S1(Em1_tr[12]) - K39[9] + S0(Am1_tr[8])) & M
    g9_m2 = (Em2_tr[13] - 2 * Am2_tr[9] - S1(Em2_tr[12]) - K39[9] + S0(Am2_tr[8])) & M
    assert g9_m1 == 0xA23330C1 and g9_m2 == 0xF03A43A0 and ((g9_m2 - g9_m1) & M) == 0x4E0712DF
    wrap_a = [i for i in range(13, 18) if ((Av0[i] ^ Av1[i]) >> 31) & 1]
    wrap_e = [i for i in range(13, 22) if ((Ev0[i] ^ Ev1[i]) >> 31) & 1]
    assert wrap_a == [] and wrap_e == [14, 21], f"Unexpected V2 bit-31 wrap: A={wrap_a} E={wrap_e}"
    print(f"  PASS: Multi-E12 gamma9 shift (M1->M2) = 0x{(g9_m2-g9_m1)&M:08x}; V2 bit-31 wrap ONLY at E[14], E[21]!")
    print(f"\nAll checks PASSED in {time.time() - t0:.2f}s.")

if __name__ == "__main__":
    main()
