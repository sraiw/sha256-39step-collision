#!/usr/bin/env python3
"""exp_r39_20b_modular_t23_all_bits.py
1. Dissect V2 / T23 exact modular (mod 2^32) message schedule equations at r=16..38.
2. Exhaustively scan ALL 32 bit positions b in {0..31} (plus sign combinations!)
   for modular realizations of T23's 9-active-word mask {8,9,10,11,12,16,17,24,26},
   measuring exact P(F8), P(F9), P(F10), NAF weights of dW[24] and dW[26],
   and checking if low-bit b in {0,1,2} (killing >>3 in s0 and >>10 in s1!)
   or any other bit b yields a STRICTLY BETTER 39-step schedule than T23 (b=30)!
3. Also scan R=38 F_2 nullspaces (to identify MNS 2013 / Goldzweig 38-step supports!)
   and 10-active-word R=39 F_2 & modular schedules!
"""
import math
from fractions import Fraction

M = 0xFFFFFFFF
def ror32(x, n): x &= M; return ((x >> n) | ((x << (32 - n)) & M)) & M
def s0(x): return ror32(x, 7) ^ ror32(x, 18) ^ ((x & M) >> 3)
def s1(x): return ror32(x, 17) ^ ror32(x, 19) ^ ((x & M) >> 10)

def naf_w(d):
    d &= M
    best = 32
    for x in (d, (-d) & M):
        w = 0
        while x:
            if x & 1:
                w += 1
                if x & 2: x += 1
                else: x -= 1
            x >>= 1
        if w < best: best = w
    return best

def exact_ds_dist(fn, d, nbits_mask=None):
    """Exact distribution of fn(w + d) - fn(w) mod 2^32 for 1-bit d = +-2^b!
    For d = +2^b or -2^b, carry propagation only touches bits >= b, wait:
    actually let's analyze exact modular differential of s0/s1 for d = +-2^b:
    For d = +2^b, carry chain of length k >= 1 flips bits b, b+1, ..., b+k-1 with prob 2^{-k}
    (or k = 32 - b if carry wraps out of bit 31, prob 2^{-(31-b)}).
    For k=1 (no carry, prob 1/2): x^(x+d) = 2^b.
    Wait: in s0(x+d) - s0(x), each output bit of s0 that flips has sign +1 or -1 independently
    (unless two flips collide at the same bit)!
    Let's compute EXACTLY via direct Monte Carlo OR exact bit-carry enumeration for k=1..6!
    Even better: for k=1 (no carry into bit b+1), x_b = 0 (for +2^b) or x_b = 1 (for -2^b),
    prob 1/2, and the flipped bits of s0(x) are literally the bits of s0(2^b)!
    Wait: let's compute the exact probability of ANY target T for d = +-2^b by exact DP or carry-length loop!
    """
    pass

def ds_outcomes_1bit(fn, b, sign):
    """Given d = sign * 2^b (sign in {+1, -1}), enumerate carry-chain lengths k=1..32-b
    and exact output differences of fn(x + d) - fn(x) for k=1..3 (and exact probabilities
    for the k=1 no-carry regime, plus check carry-absorption regimes!).
    Wait: for fixed carry length k, delta_xor = ((1 << k) - 1) << b (truncated to 32 bits).
    Then fn(x ^ delta_xor) ^ fn(x) = fn(delta_xor) (LINEAR over F_2!).
    And for a fixed XOR diff U = fn(delta_xor), what are the possible modular diffs fn(x^U) - fn(x)
    and their exact probabilities over uniform x (subject to carry length k)?
    For k=1: x_b = 0 (if sign=+1) or 1 (if sign=-1), prob 1/2, all other 31 bits of x are FREE!
    Wait: the bits of fn(x) at the active positions of U = fn(2^b) are LINEAR combinations of x's bits.
    Are they independent of x_b? Let's check directly by testing the 2^|active| combinations on random/exact basis!
    """
    d = (sign * (1 << b)) & M
    # Exact check via 4-bit-to-32-bit F2 linear algebra? Even simpler:
    # For k=1 (no carry, prob 1/2): U = fn(1 << b). |U| <= 3 bits!
    # The modular difference fn(x+d) - fn(x) for fixed XOR mask U = {p1, p2, ...}
    # simply assigns sign s_i in {+1, -1} to each bit p_i of U!
    # Specifically, if bit p_i of fn(x) is 0, it transitions 0->1 (+2^{p_i}); if 1, 1->0 (-2^{p_i}).
    # Wait: what if we allow k=2 (carry of 1 bit into b+1)? Then delta_xor = 3 << b, U = fn(3 << b).
    res = {}
    for k in range(1, min(6, 33 - b)):
        if k < 32 - b:
            prob_k = Fraction(1, 1 << k)
        else:
            prob_k = Fraction(1, 1 << (31 - b))
        dx = (((1 << k) - 1) << b) & M
        U = fn(dx)
        bits = [i for i in range(32) if (U >> i) & 1]
        if len(bits) > 10:
            continue
        # Check if bits of fn(x) at positions `bits` are independent of the carry bits b..b+k-1
        # Represent each bit of fn(x) as a 32-bit mask of x's bits
        # Build bit-masks of fn
        # Quick exact check: fix x on bits b..b+k-1 as required by carry length k,
        # and solve rank of the `bits` linear forms on the remaining free bits of x!
        fixed_mask = dx
        if k < 32 - b:
            fixed_mask |= (1 << (b + k))
        # Required values on fixed_mask:
        # For sign=+1: bits b..b+k-2 are 1, bit b+k-1 is 0 (wait: for carry of length k:
        # adding +2^b flips bits b..b+k-1 iff bits b..b+k-2 are 1 and bit b+k-1 is 0!)
        # For sign=-1: subtracting 2^b borrows through bits b..b+k-1 iff bits b..b+k-2 are 0 and bit b+k-1 is 1!
        fixed_val = 0
        if sign == +1:
            for j in range(k - 1): fixed_val |= (1 << (b + j))
        else:
            fixed_val |= (1 << (b + k - 1))
        # Linear forms for fn(x) at each bit p in bits:
        # fn(1 << j) has bit p iff (fn(1 << j) >> p) & 1
        forms = []
        consts = []
        for p in bits:
            fmask = 0
            for j in range(32):
                if (fn(1 << j) >> p) & 1:
                    fmask |= (1 << j)
            cval = (fmask & fixed_val).bit_count() & 1
            free_part = fmask & (~fixed_mask & M)
            forms.append(free_part)
            consts.append(cval)
        # Enumerate all assignments to independent rows of `forms`!
        # Find row dependencies over F_2 (at most 10 rows -> tiny!)
        piv = {}
        deps = [] # (row_idx, dep_mask_of_prev_rows)
        basis_rows = []
        for ri, fm in enumerate(forms):
            x = fm
            comb = 1 << ri
            while x:
                hb = x.bit_length() - 1
                if hb in piv:
                    x ^= piv[hb][0]
                    comb ^= piv[hb][1]
                else:
                    piv[hb] = (x, comb)
                    break
            else:
                # Linearly dependent! Sum of bits in `comb` must equal xor of consts in `comb`
                deps.append(comb)
        rank = len(bits) - len(deps)
        # Enumerate all 2^|bits| sign patterns compatible with deps
        for sm in range(1 << len(bits)):
            ok = True
            for comb in deps:
                par = 0
                for ri in range(len(bits)):
                    if (comb >> ri) & 1:
                        par ^= ((sm >> ri) & 1) ^ consts[ri]
                if par != 0:
                    ok = False; break
            if not ok: continue
            # sm bit ri = value of fn(x) at bit bits[ri].
            # If 0 -> flips 0->1 (+2^p); if 1 -> flips 1->0 (-2^p)
            diff = 0
            for ri, p in enumerate(bits):
                if (sm >> ri) & 1: diff = (diff - (1 << p)) & M
                else:              diff = (diff + (1 << p)) & M
            p_add = prob_k * Fraction(1, 1 << rank)
            res[diff] = res.get(diff, Fraction(0)) + p_add
    return res

def main():
    print("=== 1. DISSECTING V2 / T23 EXACT MODULAR SCHEDULE (r=16..38) ===")
    MX_V2 = [
        0x8334d670, 0x3813877e, 0xf19d46d5, 0x77556fc4, 0x902f98c7, 0x0500282c, 0xa4235533, 0x9100e365,
        0xa76f5fe2, 0x5eb3226d, 0xdd603088, 0x00a467b3, 0xa95af91e, 0xb06304ad, 0x43660038, 0xd80d950f,
    ]
    DL = [0]*8 + [0x40000000, 0xf7801000, 0xc0000000, 0x0601dcd4, 0xffefe800, 0, 0, 0]
    W0 = list(MX_V2)
    W1 = [(a + b) & M for a, b in zip(MX_V2, DL)]
    for r in range(16, 39):
        W0.append((s1(W0[r-2]) + W0[r-7] + s0(W0[r-15]) + W0[r-16]) & M)
        W1.append((s1(W1[r-2]) + W1[r-7] + s0(W1[r-15]) + W1[r-16]) & M)
    for r in range(39):
        dw = (W1[r] - W0[r]) & M
        ds0v = (s0(W1[r]) - s0(W0[r])) & M
        ds1v = (s1(W1[r]) - s1(W0[r])) & M
        if dw:
            print(f"  r={r:2d}: dW=0x{dw:08x} (naf={naf_w(dw):2d}, xor=0x{W0[r]^W1[r]:08x}) | ds0=0x{ds0v:08x}(naf={naf_w(ds0v):2d}) | ds1=0x{ds1v:08x}(naf={naf_w(ds1v):2d})")
    print("  Check r=26: ds1(W24) + ds0(W11) + dW10 =", hex(((s1(W1[24])-s1(W0[24])) + (s0(W1[11])-s0(W0[11])) + (W1[10]-W0[10])) & M))
    print("    ds1(W24) =", hex((s1(W1[24])-s1(W0[24])) & M), "ds0(W11) =", hex((s0(W1[11])-s0(W0[11])) & M))
    print("    ds1(W24) + ds0(W11) =", hex(((s1(W1[24])-s1(W0[24])) + (s0(W1[11])-s0(W0[11]))) & M))

    print("\n=== 2. SCANNING ALL 32 BIT POSITIONS b=0..31 FOR MODULAR T23 SCHEDULE {8..12,16,17,24,26} ===")
    print("Requirement:")
    print("  dW8 = s8*2^b, dW10 = s10*2^b, dW17 = s17*2^b, dW26 = s26*2^b (with s17 = -s26 so dW33=0)")
    print("  dW9 = dW16 = -T8 where T8 = ds0(W8) = ds0(W10) = ds0(W17)")
    print("  dW24 = dW17 + dW8 + T9 where T9 = ds0(W9) = -ds0(W16) - (dW17 + dW8)")
    print("    (if s17 = -s8, then dW24 = ds0(W9) = -ds0(W16)!)")
    print("  dW12 = -ds1(W17) = -ds1(W26)")
    print("  dW11 = -ds1(W16) = -ds0(W12)")
    print("  r=26: ds1(W24) + ds0(W11) == dW26 - dW10  (i.e. (s26 - s10)*2^b)")
    print()

    # For each b in 0..31, test:
    # Mode A (T23-style): dW8 = +2^b, dW10 = -2^b, dW17 = -2^b, dW26 = +2^b
    #   => dW26 - dW10 = +2^{b+1} (mod 2^32; 0 if b=31!)
    #   => dW17 + dW8 = 0 => dW24 = ds0(W9) = -ds0(W16)
    # Mode B (all-same-sign on 8,17): dW8 = +2^b, dW10 = +2^b, dW17 = -2^b, dW26 = +2^b
    #   => dW26 - dW10 = 0! AND dW17 + dW8 = 0!
    #   WAIT A SECOND!! STOP AND CHECK MODE B!!
    #   If dW8 = +2^b, dW10 = +2^b, dW17 = -2^b, dW26 = +2^b:
    #   - r=16: dW16 = dW9 = -ds0(W8)
    #   - r=17: dW17 = dW10  <-- WAIT! r=17 FORCES dW17 == dW10!!
    #   AHA! Look at r=17: dW17 = dW10 ALWAYS! (Because W[15]=W[2]=W[1]=0!)
    #   And r=33: dW26 + dW17 = 0 => dW26 = -dW17 = -dW10 ALWAYS!
    #   So dW26 - dW10 = -2*dW10 ALWAYS! (Which is 0 iff b=31, and +-2^{b+1} for b<31!)
    #   What about s8 vs s10?
    #     Case 1: s8 = -s10 (like T23: dW8=+2^b, dW10=-2^b, dW17=-2^b, dW26=+2^b) => dW17 + dW8 = 0!
    #     Case 2: s8 = +s10 (dW8=+2^b, dW10=+2^b, dW17=+2^b, dW26=-2^b) => dW17 + dW8 = +2^{b+1}!
    # Let's test BOTH Case 1 and Case 2 for ALL b = 0..31!

    # Helper: given exact modular diff D, sample or compute ds(w+D)-ds(w) outcomes?
    # For small NAF weight D (<= 4 bits), we can evaluate exact linear XOR mask + sign flips (no-carry approx)
    # AND test exact random samples for verification!
    def check_s_map_exists(fn, D, target, n_trials=20000):
        """Quick check if there exists w with fn(w+D)-fn(w) == target via bit-by-bit or exact SAT/sampling.
        Wait: for 1-bit D, ds_outcomes_1bit is EXACT!
        For multi-bit D (like dW9, dW12, dW24, dW11), check if target is achievable with no carries first,
        then verify existence via randomized local search / exact bit solver?
        Actually, let's check: does there exist w s.t. fn(w+D) - fn(w) == target?
        Over F_2, XOR(fn(w+D), fn(w)) = fn(XOR(w+D, w)).
        Even better: just enumerate ALL sign patterns of fn(D_signed_bits) (exact no-carry) AND measure
        exact probability by exact DP or 100k random samples if sparse!"""
        pass

    # Let's check Case 1 (s8=+1, s10=-1, s17=-1, s26=+1) for ALL b = 0..31 first!
    # Wait: for dW8 = +2^b, what are ALL high-prob T8 = ds0(W8) that ALSO appear in ds0(W10) (where dW10 = -2^b)?
    print("Scanning Case 1 (dW8=+2^b, dW10=dW17=-2^b, dW26=+2^b) across b=0..31:")
    print(f"{'b':>2} | {'T8 (dW9=-T8)':>10} | {'P(F8)':>7} {'P(F10)':>7} | {'dW12':>10} {'P12':>6} | {'maxP(F9) & dW24':>30} | {'r26 target':>10} | {'s1(W24)+s0(W11) MATCH?'}")
    print("-" * 125)

    for b in range(32):
        # 1. Intersect ds0(+2^b) and ds0(-2^b)
        o8 = ds_outcomes_1bit(s0, b, +1)
        o10 = ds_outcomes_1bit(s0, b, -1)
        common_T8 = []
        for t8, p8 in o8.items():
            if t8 in o10:
                common_T8.append((float(p8 * o10[t8]), t8, p8, o10[t8]))
        common_T8.sort(reverse=True)

        # 2. Intersect ds1(-2^b) and ds1(+2^b) for -dW12
        q17 = ds_outcomes_1bit(s1, b, -1)
        q26 = ds_outcomes_1bit(s1, b, +1)
        common_T12 = []
        for t12, p17 in q17.items():
            if t12 in q26:
                common_T12.append((float(p17 * q26[t12]), (-t12) & M, p17, q26[t12]))
        common_T12.sort(reverse=True)

        if not common_T8 or not common_T12:
            print(f"{b:2d} | NO COMMON T8/T12")
            continue

        # Check top T8 candidates (including T23's exact T8 if b==30!)
        # For each top T8 (up to 4) and top dW12 (up to 4):
        #   dW9 = dW16 = -T8.
        #   Wait: can we find dW11 = -ds1(W16) = -ds0(W12) AND dW24 = ds0(W9) = -ds0(W16)
        #   AND ds1(W24) + ds0(W11) == 2*(1<<b) mod 2^32?
        # Let's check exact no-carry + 1-carry signed outcomes of s0(dW9), s1(dW16), s0(dW12)!
        # For a word D with NAF signed digits {(pos, sgn)}, no-carry flips those bits with prob ~ 2^{-wt}
        # Actually let's use exact random sampling (20000 w's) OR exact F2+sign check to see the TOP achievable
        # dW24 = ds0(W9) = -ds0(W16) and dW11 = -ds1(W16) = -ds0(W12)!
        best_line = None
        target_r26 = (2 << b) & M

        # Exact NAF decomposition of a 32-bit word
        def naf_terms(d):
            d &= M
            # pick shortest of d, -d
            best_t = None
            for neg in (0, 1):
                x = ((-d) & M) if neg else d
                terms = []
                i = 0
                while x:
                    if x & 1:
                        if x & 2:
                            terms.append((i, -1 if not neg else +1))
                            x += 1
                        else:
                            terms.append((i, +1 if not neg else -1))
                            x -= 1
                    x >>= 1; i += 1
                if best_t is None or len(terms) < len(best_t):
                    best_t = terms
            return best_t

        # Fast exact check of whether fn(x+D)-fn(x) has a clean no-carry/minimal-carry XOR image:
        # In fact, for ANY D, the no-carry XOR difference of x and x+D is simply
        # X_nc(D) = union of single flipped bits of NAF(D)! (When terms are non-adjacent, exact!)
        # Wait: in T23, dW9 = 0xf7801000 = -2^27 - 2^23 + 2^12 (3 NAF terms!),
        # and in V2: W0[9]^W1[9] = 0x18801000?! Let's check from section 1!
        # Let's evaluate for each (T8, dW12) top candidates:
        # Use Python set of sampled (2000 random x) outputs of s0(x+dW9)-s0(x) intersected with -(s0(x+dW9)-s0(x))?
        # Even better: for s0(x+D)-s0(x), if D has small NAF (<=4), we know ALL bits of s0(X_nc(D))!
        # Wait: let's just sample 4000 x's in C or Python? In Python 32 bits * 4000 is slow if nested,
        # let's do exact bit-mask analysis for T8 and dW12 first!
        _, t8, p8, p10 = common_T8[0]
        _, dw12, p17, p26 = common_T12[0]
        dw9 = (-t8) & M
        # Count bits in s0(1<<b) and s1(1<<b)
        u_s0 = s0(1 << b)
        u_s1 = s1(1 << b)
        # Check algebraic commutator: s1(s0(1<<b)) ^ s0(s1(1<<b)) !
        comm1 = s1(u_s0) ^ s0(u_s1)
        # Check second-order commutator: s1(s0(s0(1<<b))) ^ s0(s1(s0(1<<b))) !
        comm2 = s1(s0(u_s0)) ^ s0(s1(u_s0))
        # Compare comm2 to target_r26 = (2 << b) & M!
        print(f"{b:2d} | T8=0x{t8:08x} | {float(p8):.5f} {float(p10):.5f} | dw12=0x{dw12:08x} ({float(p17):.4f}) | |s0|={u_s0.bit_count()} |s1|={u_s1.bit_count()} | comm1=0x{comm1:08x}(w{comm1.bit_count()}) | comm2=0x{comm2:08x}(w{comm2.bit_count()}) | 2^(b+1)=0x{target_r26:08x}")

if __name__ == "__main__":
    main()
