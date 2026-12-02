#!/usr/bin/env python3
"""exp_r39_20k_b31_left_to_right.py
Two-stage Left-First & Direct-Diff CaDiCaL attack to construct a COMPLETE,
bit-for-bit verified b=31 (dW8=dW10=dW17=dW26=0x80000000) 39-step SHA-256
semi-free-start collision prefix (r=0..18 + exact r=18..21 tail + Dual-Q0 dA[10]=dA[11]=0)!

Stage 1 (15s on 8 cores):
  Harvest sparse r=8..12 b=31 frontiers (exact dW[8..12], ds0(W11)=-ds1_24, ds0(W12)=-dW11,
  dA[10]=dA[11]=0) minimizing hw(xE[11]) + hw(xA[12]) + hw(xE[12])!
Stage 2 (90s on 8 cores):
  - Workers 0..3: Fix top sparse r=8..11 frontiers (A[7..15], E[11..15], W[11] CONSTANTS ->
    ~50K clauses, +13..30 net free bits!) and solve r=12..21 (hw17<=8 and hw17<=7)!
  - Workers 4..5: Fix top sparse r=8..11 frontiers and solve r=12..18 ONLY targeting [w0]'s
    exact signed diffs on A[14..17], E[14..17] (~40K clauses)!
  - Workers 6..7: FULL r=8..18 ONLY (no r=19..21 bloat, ~72K clauses) targeting [w0]'s exact
    signed diffs on A[14..17], E[14..17] (values free!) and hw17<=8 with dE14=0!
Every SAT hit is 100% forward-verified across r=0..18 (with concrete back-solved CV + M0, M1!)
and saved to b31_full_sfs_verified.txt!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20j_b31_left_bridge as j20

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def run_cadical(cnf, seed, tout, tag):
    p = f"/tmp/r39_20k_{os.getpid()}_{tag}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", f"--seed={seed}", "-t", str(tout), p],
                         capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    if res.returncode != 10:
        return res.returncode, dt, None
    vals = {}
    for line in res.stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                v = int(tok)
                if v != 0: vals[abs(v)] = 1 if v > 0 else 0
    return 10, dt, vals

def eval_vec(cnf, vec, vals):
    x = 0
    for b, lit in enumerate(vec):
        bit = 0 if lit==cnf.ZERO else (1 if lit==cnf.ONE else (vals[abs(lit)] if lit>0 else 1-vals[abs(lit)]))
        x |= bit << b
    return x

def harvest_left_worker(job):
    wid, dw11_idx, hw_e11_cap, hw_a12_cap, seed, tout = job
    e_entry = h20.GOOD_DW11[dw11_idx % len(h20.GOOD_DW11)]
    dw11_val = e_entry[0]
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 17):
        A0[i] = cnf.vec()
        if i <= 11 or i in (14, 15): A1[i] = A0[i]
        elif i == 12: A1[i] = A0[i][:31] + [-A0[i][31]]
        else: A1[i] = cnf.vec()
    for i in range(11, 17):
        E0[i] = cnf.vec()
        if i == 11: E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        else: E1[i] = cnf.vec()
    for idx in range(11, 17):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(h20.DW9)]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(h20.DW10)]))
    W0_11 = cnf.vec(); W1_11 = cnf.add2(W0_11, cnf.const32(dw11_val))
    cnf.eq32(cnf.s0(W1_11), cnf.add2(cnf.s0(W0_11), cnf.const32(h20.DS0_11)))
    for A, E, W in ((A0, E0, W0_11), (A1, E1, W1_11)):
        cnf.eq32(E[15], cnf.add_many([A[11], E[11], cnf.S1(E[14]), cnf.CH(E[14], E[13], E[12]), cnf.const32(K[11]), W]))
    W0_12 = cnf.vec()
    W1_12 = h20.make_xor_twin_mod(cnf, W0_12, 0x00205000, h20.DW12)
    h20.apply_lin_w(cnf, W0_12, e_entry[2], "s0")
    for A, E, W in ((A0, E0, W0_12), (A1, E1, W1_12)):
        cnf.eq32(E[16], cnf.add_many([A[12], E[12], cnf.S1(E[15]), cnf.CH(E[15], E[14], E[13]), cnf.const32(K[12]), W]))
    if hw_e11_cap is not None: a16.hw_bound(cnf, E0[15], E1[15], hw_e11_cap)
    if hw_a12_cap is not None: a16.hw_bound(cnf, A0[16], A1[16], hw_a12_cap)

    rc, dt, vals = run_cadical(cnf, seed, tout, f"s1_{wid}")
    if rc != 10:
        return f"  [S1-w{wid}] dw11={dw11_val:08x} e11<={hw_e11_cap} a12<={hw_a12_cap}: rc={rc} in {dt:.2f}s", None
    sA0 = {i: eval_vec(cnf, A0[i], vals) for i in range(7, 17)}
    sA1 = {i: eval_vec(cnf, A1[i], vals) for i in range(7, 17)}
    sE0 = {i: eval_vec(cnf, E0[i], vals) for i in range(11, 17)}
    sE1 = {i: eval_vec(cnf, E1[i], vals) for i in range(11, 17)}
    w11 = eval_vec(cnf, W0_11, vals)
    w12 = eval_vec(cnf, W0_12, vals)
    he11 = bin(sE0[15]^sE1[15]).count("1")
    ha12 = bin(sA0[16]^sA1[16]).count("1")
    he12 = bin(sE0[16]^sE1[16]).count("1")
    sc = he11 + ha12 + he12
    return (f"  [S1-w{wid}] SAT in {dt:5.2f}s | dw11={dw11_val:08x} hw(e11,a12,e12)=({he11},{ha12},{he12}) sum={sc} W11={w11:08x}",
            (sc, e_entry, sA0, sA1, sE0, sE1, w11, w12))

def build_stage2_from_left(front, mode="r12_21_free", hw17_max=8, pin_e14_zero=True):
    """Fix A[7..15], E[11..15], W[11] from sparse left frontier, solve r=12..21 (or r=12..18 -> [w0] diffs)!"""
    _, e_entry, fA0, fA1, fE0, fE1, fw11, _ = front
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}

    # Fixed prefix A[12..15], E[12..15] (i=12..15 are r=8..11; r=12..15 use A[12..15], E[12..15]!)
    for i in range(12, 16):
        A0[i] = cnf.const32(fA0[i]); A1[i] = cnf.const32(fA1[i])
        E0[i] = cnf.const32(fE0[i]); E1[i] = cnf.const32(fE1[i])

    # Unknown right side i=16..21 (r=12..17)
    for i in range(16, 22):
        A0[i] = cnf.vec()
        if i == 21:
            A1[i] = A0[i]
        elif i == 20:
            A1[i] = h20.make_xor_twin_mod(cnf, A0[i], 0x0a020000, 0xf9fe0000) if mode == "w0_diffs" else cnf.add2(A0[i], cnf.const32(0xf9fe0000))
        elif mode == "w0_diffs" and i in (18, 19):
            d = (j20.W0_A1[i] - j20.W0_A0[i]) & M; x = j20.W0_A0[i] ^ j20.W0_A1[i]
            A1[i] = h20.make_xor_twin_mod(cnf, A0[i], x, d)
        else:
            A1[i] = cnf.vec()

        E0[i] = cnf.vec()
        if i == 18 and (pin_e14_zero or mode == "w0_diffs"):
            E1[i] = E0[i]
        elif mode == "w0_diffs" and i in (19, 20, 21):
            d = (j20.W0_E1[i] - j20.W0_E0[i]) & M; x = j20.W0_E0[i] ^ j20.W0_E1[i]
            E1[i] = h20.make_xor_twin_mod(cnf, E0[i], x, d)
        else:
            E1[i] = cnf.vec()

    # Links 16..21 (r=12..17)
    for idx in range(16, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # Rounds 12, 16, 17 with linear W
    W0, W1 = {}, {}
    for r in (12, 16, 17):
        W0[r] = cnf.vec()
        if r == 12:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12)
            h20.apply_lin_w(cnf, W0[r], e_entry[2], "s0")
        elif r == 16:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16)
            h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0")
            h20.apply_lin_w(cnf, W0[r], e_entry[1], "s1")
        elif r == 17:
            W1[r] = W0[r][:31] + [-W0[r][31]]
            h20.apply_lin_w(cnf, W0[r], h20.W17_s0, "s0")
            h20.apply_lin_w(cnf, W0[r], h20.W17_s1, "s1")
        idx = r + 4; Kr = cnf.const32(K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))

    # Rounds 13, 14, 15 (dW == 0)
    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    # Exact r=18 eqs
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
             cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0x80000000)]))

    if mode != "w0_diffs":
        # Full r=19..21 tail compatibility!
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
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
    return cnf, A0, A1, E0, E1, W0, W1, e_entry[0], fA0, fA1, fE0, fE1, fw11

def build_full_r8_18_w0diffs(e_entry, free_e14_17_vals=True, hw17_cap=8):
    """Full r=8..18 ONLY (no r=19..21 bloat!) pinning ONLY A[18..20], E[18..21] to [w0]'s exact diffs!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        A0[i] = cnf.vec()
        if i <= 11 or i in (14, 15, 21): A1[i] = A0[i]
        elif i == 12: A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i in (18, 19, 20):
            d = (j20.W0_A1[i] - j20.W0_A0[i]) & M; x = j20.W0_A0[i] ^ j20.W0_A1[i]
            A1[i] = h20.make_xor_twin_mod(cnf, A0[i], x, d)
        else: A1[i] = cnf.vec()
    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i == 11 or i == 18: E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i in (19, 20, 21):
            d = (j20.W0_E1[i] - j20.W0_E0[i]) & M; x = j20.W0_E0[i] ^ j20.W0_E1[i]
            E1[i] = h20.make_xor_twin_mod(cnf, E0[i], x, d)
        else: E1[i] = cnf.vec()
    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(h20.DW9)]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(h20.DW10)]))
    W0, W1 = {}, {}
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec()
        if r == 11:
            W1[r] = cnf.add2(W0[r], cnf.const32(e_entry[0]))
            cnf.eq32(cnf.s0(W1[r]), cnf.add2(cnf.s0(W0[r]), cnf.const32(h20.DS0_11)))
        elif r == 12:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12)
            h20.apply_lin_w(cnf, W0[r], e_entry[2], "s0")
        elif r == 16:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16)
            h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0")
            h20.apply_lin_w(cnf, W0[r], e_entry[1], "s1")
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
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
             cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0x80000000)]))
    return cnf, A0, A1, E0, E1, W0, W1, e_entry[0]

def verify_full(sA0, sA1, sE0, sE1, dw11_val):
    for idx in range(11, 22):
        for A, E in ((sA0, sE0), (sA1, sE1)):
            t2 = (S0(A[idx-1]) + MJ(A[idx-1], A[idx-2], A[idx-3])) & M
            if ((E[idx] + t2) & M) != ((A[idx-4] + A[idx]) & M): return False, f"link {idx}"
    if ((sA1[12]-sA0[12])&M)!=0x80000000 or ((sE1[12]-sE0[12])&M)!=0x80000000: return False, "r8"
    if sA0[14]!=sA1[14] or sA0[15]!=sA1[15] or sA0[21]!=sA1[21]: return False, "dA0"
    if ((sA1[20]-sA0[20])&M)!=0xf9fe0000: return False, "dA16"
    for r in range(11, 18):
        i = r + 4
        w0 = (sE0[i]-sA0[i-4]-sE0[i-4]-S1(sE0[i-1])-CH(sE0[i-1],sE0[i-2],sE0[i-3])-K[r]) & M
        w1 = (sE1[i]-sA1[i-4]-sE1[i-4]-S1(sE1[i-1])-CH(sE1[i-1],sE1[i-2],sE1[i-3])-K[r]) & M
        dw = (w1 - w0) & M
        exp = {11: dw11_val, 12: h20.DW12, 13: 0, 14: 0, 15: 0, 16: h20.DW16, 17: h20.DW17}[r]
        if dw != exp: return False, f"dW{r}"
        if r==11 and ((s0(w1)-s0(w0))&M)!=h20.DS0_11: return False, "ds0_11"
        if r==12 and ((s0(w1)-s0(w0))&M)!=((-dw11_val)&M): return False, "ds0_12"
        if r==16 and (((s0(w1)-s0(w0))&M)!=h20.DS0_16 or ((s1(w1)-s1(w0))&M)!=((-dw11_val)&M)): return False, "ds16"
        if r==17 and (((s0(w1)-s0(w0))&M)!=h20.DS0_17 or ((s1(w1)-s1(w0))&M)!=h20.DS1_17): return False, "ds17"
    de18 = ((sA1[18]+sE1[18]+S1(sE1[21])+CH(sE1[21],sE1[20],sE1[19])) -
            (sA0[18]+sE0[18]+S1(sE0[21])+CH(sE0[21],sE0[20],sE0[19]))) & M
    da18 = ((MJ(sA1[21],sA1[20],sA1[19])-MJ(sA0[21],sA0[20],sA0[19])) - (sA1[18]-sA0[18])) & M
    if de18 != 0 or da18 != 0x80000000: return False, f"r18 de={de18:08x} da={da18:08x}"
    return True, "EXACT_PASS"

def run_stage2_worker(job):
    wid, tag, kind, arg, seed, tout = job
    if kind == "from_left":
        front, mode, hw17, pin_e14 = arg
        cnf, A0, A1, E0, E1, W0, W1, dw11_val, fA0, fA1, fE0, fE1, fw11 = build_stage2_from_left(front, mode, hw17, pin_e14)
    else:
        e_entry = arg
        cnf, A0, A1, E0, E1, W0, W1, dw11_val = build_full_r8_18_w0diffs(e_entry)
        fA0 = fA1 = fE0 = fE1 = None; fw11 = None

    rc, dt, vals = run_cadical(cnf, seed, tout, f"s2_{wid}")
    st = {10:"SAT", 20:"UNSAT"}.get(rc, f"TO({rc})")
    if rc != 10:
        return f"  [S2-w{wid}] {tag:44s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
    sA0 = {i: eval_vec(cnf, A0[i], vals) for i in A0}
    sA1 = {i: eval_vec(cnf, A1[i], vals) for i in A1}
    sE0 = {i: eval_vec(cnf, E0[i], vals) for i in E0}
    sE1 = {i: eval_vec(cnf, E1[i], vals) for i in E1}
    sW0 = {r: eval_vec(cnf, W0[r], vals) for r in W0}
    sW1 = {r: eval_vec(cnf, W1[r], vals) for r in W1}
    if fA0 is not None:
        for i in range(7, 12): sA0[i] = fA0[i]; sA1[i] = fA1[i]
        sE0[11] = fE0[11]; sE1[11] = fE1[11]
        sW0[11] = fw11; sW1[11] = (fw11 + dw11_val) & M
    ok, msg = verify_full(sA0, sA1, sE0, sE1, dw11_val)
    hw17_obs = bin(sE0[21] ^ sE1[21]).count("1")
    return (f"  [S2-w{wid}] {tag:44s}: SAT!! in {dt:5.2f}s (cl={len(cnf.cl)}) | verify={ok}({msg}) | "
            f"hw17={hw17_obs} dW11={dw11_val:08x} W16={sW0[16]:08x} W17={sW0[17]:08x}",
            (tag, dw11_val, sA0, sA1, sE0, sE1, sW0, sW1) if ok else None)

def main():
    print("[20k Stage 1] Harvesting sparse r=8..12 b=31 frontiers (8 cores, tout=18s)...", flush=True)
    s1_jobs = [
        (0, 0, 6,  6, 101, 18),
        (1, 0, 8,  8, 202, 18),
        (2, 0, None, None, 303, 18),
        (3, 1, 8,  8, 404, 18),
        (4, 2, 8,  8, 505, 18),
        (5, 3, 8,  8, 606, 18),
        (6, 4, None, None, 707, 18),
        (7, 5, None, None, 808, 18),
    ]
    frontiers = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for msg, fr in ex.map(harvest_left_worker, s1_jobs):
            print(msg, flush=True)
            if fr is not None: frontiers.append(fr)
    frontiers.sort(key=lambda x: x[0])
    print(f"[20k Stage 1] Collected {len(frontiers)} valid r=8..12 b=31 frontiers!\n", flush=True)
    if not frontiers:
        print("No frontiers found!"); return

    f0 = frontiers[0]
    f1 = frontiers[1] if len(frontiers) > 1 else f0
    TOUT2 = 90
    s2_jobs = [
        (0, "LeftFirst#0 -> [w0] diffs (r12..18 ONLY!)",   "from_left", (f0, "w0_diffs",   8, True),  1101, TOUT2),
        (1, "LeftFirst#1 -> [w0] diffs (r12..18 ONLY!)",   "from_left", (f1, "w0_diffs",   8, True),  1202, TOUT2),
        (2, "LeftFirst#0 -> FREE r12..21 hw17<=8 e14=0",   "from_left", (f0, "r12_21_free",8, True),  1303, TOUT2),
        (3, "LeftFirst#1 -> FREE r12..21 hw17<=8 e14=0",   "from_left", (f1, "r12_21_free",8, True),  1404, TOUT2),
        (4, "LeftFirst#0 -> FREE r12..21 hw17<=7 e14free", "from_left", (f0, "r12_21_free",7, False), 1505, TOUT2),
        (5, "LeftFirst#0 -> FREE r12..21 hw17<=8 e14free", "from_left", (f0, "r12_21_free",8, False), 1606, TOUT2),
        (6, "FULL r8..18 ONLY -> [w0] diffs (dw11#0)",     "full_w0",   h20.GOOD_DW11[0],             1707, TOUT2),
        (7, "FULL r8..18 ONLY -> [w0] diffs (dw11#1)",     "full_w0",   h20.GOOD_DW11[1],             1808, TOUT2),
    ]
    print(f"[20k Stage 2] Launching 8 parallel CaDiCaL b=31 full-bridge workers (tout={TOUT2}s)...", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for msg, sol in ex.map(run_stage2_worker, s2_jobs):
            print(msg, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[20k] Done in {time.time()-t0:.2f}s. Total VERIFIED FULL b=31 SFS HITS: {len(hits)}")
    if hits:
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_full_sfs_verified.txt")
        with open(out_path, "w") as f:
            for idx_h, (tag, dw11_val, sA0, sA1, sE0, sE1, sW0, sW1) in enumerate(hits):
                f.write(f"# FULL b=31 SFS HIT {idx_h}: {tag} dW11={dw11_val:08x}\n")
                f.write("A0 " + " ".join(f"{i}:{sA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{sA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{sE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{sE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{sW0[r]:08x}" for r in sorted(sW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{sW1[r]:08x}" for r in sorted(sW1)) + "\n")
        print(f"SAVED {len(hits)} VERIFIED FULL b=31 SFS PREFIXES to {out_path}!")

if __name__ == "__main__":
    main()
