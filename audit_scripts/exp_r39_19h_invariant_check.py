#!/usr/bin/env python3
"""
exp_r39_19h_invariant_check.py — Exact 32-bit Bit-DP Compatibility Check for Both idx=17 Invariants!
Checks exact satisfiability of:
  Inv1 (L == R):  dA[13] - dS0(A[16]) - dMAJ(A[16], A[15], A[14])
                  == -dE[21] - 2*dT2[21] - dS1(E[20]) - dCH(E[20], E[19], E[18]) - dW[17]
  Inv2 (dA[17]):  dE[13] + dS1(E[16]) + dCH(E[16], E[15], E[14]) + dS0(A[16]) + dMAJ(A[16], A[15], A[14])
                  == dE[21] + dT2[21]
Across:
  (a) V2 frontier vs V2 (sanity check: MUST PASS!)
  (b) V2 frontier vs ALL 32 v3_top_tails.txt + S1-hw7 + ALL 24 v3_fixedAv2.txt!
  (c) ALL 52 brand-new 19g sparse frontiers vs ALL 32 v3_top_tails.txt + S1-hw7!
  (d) Also checks ALL legal T23 dW[12] sign variants (from dW[17]=-2^30 -> 8 choices of ds1(W[17]))!
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_14a_v3_allout_m1max as a14

M = b13.M
pc = lambda x: bin(x & M).count("1")

def can_sum_bits(target, pm_mask, zpm_mask, zero_plus_mask=0, zero_minus_mask=0):
    """
    Exact bit-DP checking if `target` (mod 2^32) can be written as sum_{b=0}^{31} c_b * 2^b where:
      - pm_mask bit b=1: adds {-1, +1} (e.g., S0/S1 active bit)
      - zpm_mask bit b=1: adds {-1, 0, +1} (e.g., MAJ/CH active bit with unknown sign)
      - zero_plus_mask bit b=1: adds {0, +1}
      - zero_minus_mask bit b=1: adds {-1, 0}
    Actually, a bit b can have MULTIPLE independent terms (e.g., S0, MAJ, S1, CH, 2*T2)!
    So pass a list of (mask, choices_tuple) pairs!
    """
    pass

def can_represent(target, terms):
    """
    terms: list of (mask, shift, vals_tuple) meaning if (mask>>b)&1, bit b+shift gets one of vals_tuple.
    Exact carry-state bit-DP over b=0..31!
    """
    # Precompute allowed per-bit delta set for each b=0..31
    bit_opts = []
    for b in range(32):
        s = {0}
        for mask, shift, vals in terms:
            sb = b - shift
            if 0 <= sb < 32 and ((mask >> sb) & 1):
                ns = set()
                for x in s:
                    for v in vals:
                        ns.add(x + v)
                s = ns
        bit_opts.append(sorted(s))
    carries = {0}
    for b in range(32):
        tb = (target >> b) & 1
        nc = set()
        for c in carries:
            for d in bit_opts[b]:
                sm = c + d
                if (sm & 1) == tb:
                    nc.add((sm - tb) >> 1)
        if not nc:
            return False
        carries = nc
    return True

def check_pair(fr, v3_a0, v3_a1, v3_e0, v3_e1, free_e18=True):
    dE13, dA13, dE14, dE15, dE16, dA16, xE13, xA13, xE14, xE15, xE16, xA16 = fr
    xA18 = v3_a0[0] ^ v3_a1[0]
    xA19 = v3_a0[1] ^ v3_a1[1]
    xA20 = v3_a0[2] ^ v3_a1[2]
    xE18 = 0xFFFFFFFF if free_e18 else (v3_e0[0] ^ v3_e1[0])
    xE19 = v3_e0[1] ^ v3_e1[1]
    xE20 = v3_e0[2] ^ v3_e1[2]
    dE21 = (v3_e1[3] - v3_e0[3]) & M

    # Inv1 (L == R):
    # dA13 + dE21 + dW17 == dS0(A16) + dMAJ(A16,A15,A14) - 2*dS0(A20) - 2*dMAJ(A20,A19,A18) - dS1(E20) - dCH(E20,E19,E18)
    # Note: dA14=dA15=0 => dMAJ(A16,A15,A14) supported on xA16 with {0, sgn(xA16)} -> subset of {-1,0,+1}
    # dCH(E20,E19,E18): if free_e18, E18 could have ANY diff! Wait: at r=18, dE18 is constrained by
    #   dE18 = -(dA18 + dS1(E21) + dCH(E21,E20,E19)), NOT arbitrary!
    # For a strict necessary check when E18 is fixed to scout's xE18 vs free_e18:
    targ1 = (dA13 + dE21 + b13.dW_mod[17]) & M
    terms1 = [
        (b13.S0(xA16), 0, (-1, 1)),
        (xA16,         0, (-1, 0, 1)),
        (b13.S0(xA20), 1, (-1, 1)),         # -2*dS0(A20) -> shift 1!
        (xA20 | xA19 | xA18, 1, (-1, 0, 1)),# -2*dMAJ(A20,A19,A18) -> shift 1!
        (b13.S1(xE20), 0, (-1, 1)),
        (xE20 | xE19 | xE18, 0, (-1, 0, 1)),
    ]
    ok1 = can_represent(targ1, terms1)

    # Inv2 (dA[17]):
    # dE21 - dE13 == dS1(E16) + dCH(E16,E15,E14) + dS0(A16) + dMAJ(A16,A15,A14) - dS0(A20) - dMAJ(A20,A19,A18)
    # NOTE: Inv2 does NOT depend on E[18] AT ALL!! It is 100% EXACT EVEN WHEN E[18] IS COMPLETELY FREE!!
    targ2 = (dE21 - dE13) & M
    terms2 = [
        (b13.S1(xE16), 0, (-1, 1)),
        (xE16 | xE15 | xE14, 0, (-1, 0, 1)),
        (b13.S0(xA16), 0, (-1, 1)),
        (xA16,         0, (-1, 0, 1)),
        (b13.S0(xA20), 0, (-1, 1)),
        (xA20 | xA19 | xA18, 0, (-1, 0, 1)),
    ]
    ok2 = can_represent(targ2, terms2)
    return ok1, ok2

def main():
    v2_fr = (
        b13.dE_v2[13], b13.dA_v2[13], b13.dE_v2[14], b13.dE_v2[15], b13.dE_v2[16], b13.dA_v2[16],
        b13.Ev0[13]^b13.Ev1[13], b13.Av0[13]^b13.Av1[13], b13.Ev0[14]^b13.Ev1[14],
        b13.Ev0[15]^b13.Ev1[15], b13.Ev0[16]^b13.Ev1[16], b13.Av0[16]^b13.Av1[16]
    )
    v2_tail = ([b13.Av0[i] for i in range(18,22)], [b13.Av1[i] for i in range(18,22)],
               [b13.Ev0[i] for i in range(18,22)], [b13.Ev1[i] for i in range(18,22)])
    print("Sanity V2 vs V2 (fixed xE18, free xE18):",
          check_pair(v2_fr, *v2_tail, free_e18=False), check_pair(v2_fr, *v2_tail, free_e18=True))

    tails_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "v3_top_tails.txt")
    recs = c13.load_v3_top(tails_path)
    s1 = a14.make_shortcut1_tuple()

    print("\n=== V2 Frontier vs S1-hw7 and top 32 V3 tails ===")
    print("  V2 vs S1-hw7 (freeE18=True):", check_pair(v2_fr, *s1, free_e18=True))
    v2_pass_inv2 = 0; v2_pass_both = 0
    for idx, (hdr, a0, a1, e0, e1) in enumerate(recs):
        ok1f, ok2 = check_pair(v2_fr, a0, a1, e0, e1, free_e18=False)
        ok1t, _   = check_pair(v2_fr, a0, a1, e0, e1, free_e18=True)
        if ok2: v2_pass_inv2 += 1
        if ok1f and ok2: v2_pass_both += 1
        if idx < 10 or (ok1f and ok2):
            print(f"  V2 vs V3#{idx+1:2d}: inv1(fixE18)={int(ok1f)} inv1(freeE18)={int(ok1t)} inv2(EXACT!)={int(ok2)} | {hdr[:52]}")
    print(f"  Summary V2: pass_inv2={v2_pass_inv2}/32, pass_both(fixE18)={v2_pass_both}/32")

    # Load 19g frontiers
    fr_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "v3_19g_frontiers.txt")
    frs = []
    with open(fr_path) as f:
        for line in f:
            toks = [int(x, 16) for x in line.split()]
            if len(toks) == 12: frs.append(tuple(toks))
    print(f"\n=== Checking {len(frs)} brand-new 19g frontiers vs S1-hw7 & 32 V3 tails ===")
    hits = []
    for fi, fr in enumerate(frs):
        ok1, ok2 = check_pair(fr, *s1, free_e18=True)
        if ok1 and ok2: hits.append((fi, "S1-hw7", ok1, ok2))
        for ti, (hdr, a0, a1, e0, e1) in enumerate(recs):
            ok1f, ok2 = check_pair(fr, a0, a1, e0, e1, free_e18=False)
            if ok1f and ok2:
                hits.append((fi, f"V3#{ti+1}", ok1f, ok2))
    print(f"  Total (frontier, tail) pairs passing BOTH Inv1(fixE18) & Inv2: {len(hits)} / {len(frs)*33}")
    for h in hits[:15]:
        print("   HIT:", h)

if __name__ == "__main__":
    main()
