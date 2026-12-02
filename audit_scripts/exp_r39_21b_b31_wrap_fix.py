#!/usr/bin/env python3
"""exp_r39_21b_b31_wrap_fix.py — Breakthrough Discovery Test!
We just discovered WHY rotl1(V2) hit UNSAT in 0.74s:
  Rotating V2 left by 1 bit wraps bit 31 -> bit 0, introducing ONLY a +-1..+-2 carry
  discrepancy at bit 0 (e.g. dS0(A[17]) became ODD while dA[18] was forced EVEN)!
  Every single round equation r=8..17 of rotl1(V2) matches to within +-1..+-2 at bit 0!

Here we fix the bit-0 wraparound cleanly by relaxing ONLY:
  - Free low bits / expanded sparse support masks around rotl1(V2) (zeroing ONLY the clean
    inactive bits of rotl1(V2) so CaDiCaL doesn't drown in 2^320 unconstrained bits, while
    giving it exact freedom on the bit-0..3 wrap zone + rotated S0/S1 targets of bit 0!)
  - Keeping exact b=31 schedule (dW11=2*V2=0x0c03b9a8 OR free dW11) and exact r=18..21 tail!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def dilate_mask(x, rad=1, extra_bits=0):
    """Expand active bit mask x by +-rad bits (for carries) plus extra_bits."""
    out = x | extra_bits
    for d in range(1, rad + 1):
        out |= ((x << d) & M) | (x >> d)
    return out & M

# Exact rotl1(V2) XOR masks (including i=14 and i=17!)
XA_R1 = {i: h20.xA_R1[i] for i in range(12, 22)}
XE_R1 = {i: h20.xE_R1[i] for i in range(12, 22)}
# Bits that S0(1) = {30, 19, 10} and S1(1) = {26, 21, 7} hit when bit 0 flips!
WRAP_A = 0x0000000F | S0(1) | S0(2)
WRAP_E = 0x0000000F | S1(1) | S1(2)

def constrain_xor_superset(cnf, u0, u1, allow_mask):
    """Force u0[b] == u1[b] for every bit b NOT in allow_mask!
    Zero modular-difference lock -> allows ANY signs/carries inside allow_mask!"""
    for b in range(32):
        if not ((allow_mask >> b) & 1):
            cnf.eq_bit(u1[b], u0[b])

def build_b31_relaxed(mode, use_dw11_2v2=True, ds0_11=l20.BEST_DS0_11,
                      include_r19_21=True, hw17_max=8, pin_left_exact=False):
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}

    # Choose allowed active XOR bit masks per word
    if mode == "tight_wrap":
        # Allow rotl1(V2) active bits + +-1 carry + bit-0 wrap zone on middle words!
        allow_A = {
            13: dilate_mask(XA_R1[13], 0, 0) if pin_left_exact else dilate_mask(XA_R1[13], 1, 0x7),
            16: dilate_mask(XA_R1[16], 1, 0xF),
            17: dilate_mask(XA_R1[17], 1, WRAP_A),
            18: dilate_mask(XA_R1[18], 1, 0),
            19: dilate_mask(XA_R1[19], 1, 0),
            20: 0x0a020000,
        }
        allow_E = {
            13: dilate_mask(XE_R1[13], 0, 0) if pin_left_exact else dilate_mask(XE_R1[13], 1, 0x7),
            14: M, # E10 is dense anyway
            15: dilate_mask(XE_R1[15], 1, 0xF),
            16: dilate_mask(XE_R1[16], 1, 0xF),
            17: dilate_mask(XE_R1[17], 1, WRAP_E),
            18: 0, # dE[14] = 0!
            19: dilate_mask(XE_R1[19], 1, 0x3),
            20: dilate_mask(XE_R1[20], 1, 0x3),
            21: M,
        }
    elif mode == "wide_mid":
        # Exact rotl1(V2) at edges (r=8,9,14,15,16), wide dilated middle (r=10..13) + free E17!
        allow_A = {
            13: XA_R1[13],
            16: dilate_mask(XA_R1[16], 2, WRAP_A),
            17: M,
            18: dilate_mask(XA_R1[18], 1, 0x3),
            19: dilate_mask(XA_R1[19], 1, 0x3),
            20: 0x0a020000,
        }
        allow_E = {
            13: XE_R1[13],
            14: M,
            15: dilate_mask(XE_R1[15], 2, WRAP_E),
            16: dilate_mask(XE_R1[16], 2, WRAP_E),
            17: M,
            18: 0,
            19: dilate_mask(XE_R1[19], 2, 0xF),
            20: dilate_mask(XE_R1[20], 2, 0xF),
            21: M,
        }
    elif mode == "free_A12_A13_only":
        # Keep EXACT rotl1(V2) modular diffs on r=8,9,11,14,15,16, ONLY relax A12(i=16), E12(i=16), A13(i=17), E13(i=17) & E15..17!
        allow_A = {13: XA_R1[13], 16: M, 17: M, 18: XA_R1[18], 19: XA_R1[19], 20: 0x0a020000}
        allow_E = {13: XE_R1[13], 14: M, 15: XE_R1[15], 16: M, 17: M, 18: 0, 19: dilate_mask(XE_R1[19], 1, 0xF), 20: dilate_mask(XE_R1[20], 1, 0xF), 21: M}
    elif mode == "free_signs_rotl1":
        # Exact rotl1(V2) bit positions + bit-0 wrap, NO locked modular signs!
        allow_A = {
            13: dilate_mask(XA_R1[13], 1, 0x3),
            16: dilate_mask(XA_R1[16], 1, 0x7),
            17: M,
            18: dilate_mask(XA_R1[18], 1, 0x3),
            19: dilate_mask(XA_R1[19], 1, 0x3),
            20: dilate_mask(0x0a020000, 1, 0),
        }
        allow_E = {
            13: dilate_mask(XE_R1[13], 1, 0x3),
            14: M,
            15: dilate_mask(XE_R1[15], 1, 0x7),
            16: dilate_mask(XE_R1[16], 1, 0x7),
            17: M,
            18: 0,
            19: dilate_mask(XE_R1[19], 1, 0x7),
            20: dilate_mask(XE_R1[20], 1, 0x7),
            21: M,
        }

    for i in range(7, 22):
        A0[i] = cnf.vec()
        if i <= 11 or i in (14, 15, 21):
            A1[i] = A0[i]
        elif i == 12:
            A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i == 20:
            # Always require exact dA[16] = 0xf9fe0000 for r=19..24 tail!
            A1[i] = cnf.add2(A0[i], cnf.const32(0xf9fe0000))
            constrain_xor_superset(cnf, A0[i], A1[i], allow_A[20])
        elif pin_left_exact and i == 13:
            A1[i] = h20.make_xor_twin_mod(cnf, A0[i], h20.xA_R1[13], h20.dA_R1[13])
        else:
            A1[i] = cnf.vec()
            if allow_A[i] != M:
                constrain_xor_superset(cnf, A0[i], A1[i], allow_A[i])

    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i == 11: E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i == 18: E1[i] = E0[i] # dE[14] = 0
        elif pin_left_exact and i == 13:
            E1[i] = h20.make_xor_twin_mod(cnf, E0[i], h20.xE_R1[13], h20.dE_R1[13])
        else:
            E1[i] = cnf.vec()
            if allow_E[i] != M:
                constrain_xor_superset(cnf, E0[i], E1[i], allow_E[i])

    # A-E links for idx=11..21
    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # r=9, r=10
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(h20.DW9)]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(h20.DW10)]))

    W0, W1 = {}, {}
    dW11_vec = cnf.const32(l20.DW11_2V2) if use_dw11_2v2 else cnf.vec()
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec()
        if r == 11:
            W1[r] = cnf.add2(W0[r], dW11_vec)
            if ds0_11 is not None:
                cnf.eq32(cnf.s0(W1[r]), cnf.add2(cnf.s0(W0[r]), cnf.const32(ds0_11)))
        elif r == 12:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12)
            if use_dw11_2v2: h20.apply_lin_w(cnf, W0[r], l20.SP12_2V2, "s0")
            else: cnf.eq32(cnf.add2(cnf.s0(W1[r]), dW11_vec), cnf.s0(W0[r]))
        elif r == 16:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16)
            h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0")
            if use_dw11_2v2: h20.apply_lin_w(cnf, W0[r], l20.SP16_2V2, "s1")
            else: cnf.eq32(cnf.add2(cnf.s1(W1[r]), dW11_vec), cnf.s1(W0[r]))
        elif r == 17:
            W1[r] = W0[r][:31] + [-W0[r][31]]
            h20.apply_lin_w(cnf, W0[r], h20.W17_s0, "s0")
            h20.apply_lin_w(cnf, W0[r], h20.W17_s1, "s1")
        idx = r + 4; Kr = cnf.const32(K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))

    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    # r=18 exact boundary: dE[18]=0, dA[18]=0x80000000
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
             cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0x80000000)]))

    if include_r19_21:
        A0_18 = cnf.vec(); A1_18 = A0_18[:31] + [-A0_18[31]]
        E0_18 = cnf.vec(); E1_18 = E0_18
        E0_19 = cnf.vec(); E1_19 = h20.make_xor_twin_mod(cnf, E0_19, 0x00100040, 0xfff00040)
        E0_20 = cnf.vec(); E1_20 = h20.make_xor_twin_mod(cnf, E0_20, 0x06020000, 0xf9fe0000)
        cnf.eq32(cnf.add_many([A1[19], E1[19], cnf.CH(E1_18, E1[21], E1[20])]),
                 cnf.add_many([A0[19], E0[19], cnf.CH(E0_18, E0[21], E0[20]), cnf.const32(0xfff00040)]))
        cnf.eq32(cnf.add_many([cnf.S0(A1_18), cnf.MAJ(A1_18, A1[21], A1[20]), A0[19], cnf.const32(0xfff00040)]),
                 cnf.add_many([cnf.S0(A0_18), cnf.MAJ(A0_18, A0[21], A0[20]), A1[19]]))
        cnf.eq32(cnf.add_many([E1[20], cnf.S1(E1_19), cnf.CH(E1_19, E1_18, E1[21])]),
                 cnf.add_many([E0[20], cnf.S1(E0_19), cnf.CH(E0_19, E0_18, E0[21])]))
        cnf.eq32(cnf.add_many([E1[21], cnf.S1(E1_20), cnf.CH(E1_20, E1_19, E1_18)]),
                 cnf.add_many([E0[21], cnf.S1(E0_20), cnf.CH(E0_20, E0_19, E0_18)]))

    if hw17_max is not None:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
    return cnf, A0, A1, E0, E1, W0, W1, dW11_vec, ds0_11

def run_job(job):
    wid, tag, kw, seed, tout = job
    cnf, A0, A1, E0, E1, W0, W1, dW11_vec, ds0_11 = build_b31_relaxed(**kw)
    rc, dt, vals = l20.run_cadical(cnf, seed, tout, f"21b_{wid}")
    st = {10: "SAT", 20: "UNSAT"}.get(rc, f"TO({rc})")
    if rc != 10:
        return f"  [w{wid}] {tag:44s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
    sA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(7, 22)}
    sA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(7, 22)}
    sE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
    sE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
    sW0 = {r: l20.eval_vec(cnf, W0[r], vals) for r in W0}
    sW1 = {r: l20.eval_vec(cnf, W1[r], vals) for r in W1}
    dw11_val = l20.eval_vec(cnf, dW11_vec, vals)
    obs_ds0_11 = (s0(sW1[11]) - s0(sW0[11])) & M
    ok, msg = l20.verify_full(sA0, sA1, sE0, sE1, dw11_val, obs_ds0_11)
    hw17 = bin(sE0[21] ^ sE1[21]).count("1")
    hw16 = bin(sE0[20] ^ sE1[20]).count("1")
    return (f"  [w{wid}] {tag:44s}: SAT!! in {dt:5.2f}s (cl={len(cnf.cl)}) | ok={ok}({msg}) | "
            f"hw17={hw17} hw16={hw16} dW11={dw11_val:08x} ds0_11={obs_ds0_11:08x} W16={sW0[16]:08x} W17={sW0[17]:08x}",
            (tag, dw11_val, obs_ds0_11, sA0, sA1, sE0, sE1, sW0, sW1) if ok else None)

def main():
    TOUT = 45
    jobs = [
        (0, "tight_wrap r8..21 hw17<=8 (pinL=T)", dict(mode="tight_wrap", include_r19_21=True, hw17_max=8, pin_left_exact=True), 101, TOUT),
        (1, "tight_wrap r8..21 hw17<=8 (pinL=F)", dict(mode="tight_wrap", include_r19_21=True, hw17_max=8, pin_left_exact=False), 202, TOUT),
        (2, "tight_wrap r8..21 hw17<=8 (ds0_11=FREE)", dict(mode="tight_wrap", ds0_11=None, include_r19_21=True, hw17_max=8, pin_left_exact=False), 303, TOUT),
        (3, "free_signs_rotl1 r8..21 hw17<=8", dict(mode="free_signs_rotl1", include_r19_21=True, hw17_max=8), 404, TOUT),
        (4, "free_signs_rotl1 r8..21 hw17<=7!!", dict(mode="free_signs_rotl1", include_r19_21=True, hw17_max=7), 505, TOUT),
        (5, "free_signs_rotl1 r8..21 ds0_11=FREE hw<=8", dict(mode="free_signs_rotl1", ds0_11=None, include_r19_21=True, hw17_max=8), 606, TOUT),
        (6, "wide_mid r8..21 hw17<=8", dict(mode="wide_mid", include_r19_21=True, hw17_max=8), 707, TOUT),
        (7, "free_A12_A13_only r8..21 hw17<=8", dict(mode="free_A12_A13_only", include_r19_21=True, hw17_max=8), 808, TOUT),
    ]
    print(f"[21b] Testing bit-0 wraparound fix for FULL 10-round b=31 SFS prefix (8 cores, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for hdr, sol in ex.map(run_job, jobs):
            print(hdr, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[21b] Done in {time.time()-t0:.2f}s. VERIFIED FULL b=31 HITS: {len(hits)}")
    if hits:
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_WRAPFIX_HITS.txt")
        with open(out_path, "w") as f:
            for idx_h, (tag, dw11_val, ds0_11, sA0, sA1, sE0, sE1, sW0, sW1) in enumerate(hits):
                f.write(f"# FULL b=31 WRAPFIX HIT {idx_h}: {tag} dW11={dw11_val:08x} ds0_11={ds0_11:08x}\n")
                f.write("A0 " + " ".join(f"{i}:{sA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{sA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{sE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{sE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{sW0[r]:08x}" for r in sorted(sW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{sW1[r]:08x}" for r in sorted(sW1)) + "\n")
        print(f"SAVED {len(hits)} VERIFIED FULL b=31 HITS to {out_path}!")

if __name__ == "__main__":
    main()
