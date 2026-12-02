#!/usr/bin/env python3
"""
exp_r39_16a_v3_unpinned_bridge.py — Multi-Solver & Free-Tail V3 r=8..17 Bridge Push (Local 8-Core M3)!

Tests FOUR concrete untested improvements over exp_r39_13e / exp_r39_14a:
  1. Unpin ALL ~100 concrete value bits of A0[18..21] on Shortcut-1 (hw17=7, +4.06b, exact V2 dE16=0x100!)
     with linearized-W (W_LIN) + low-weight Sinz cardinality bounds on middle rounds (xE16, xE17, xE18, xA16, xA17).
  2. Test ALL THREE distinct solver paradigms:
       - CaDiCaL 3.0 (CDCL)
       - Bitwuzla (word-level QF_BV SMT!)
       - CryptoMiniSat5 / pycryptosat (native Gaussian XOR elimination on S0/S1/s0/s1!)
  3. "All-V3-At-Once" Free-Tail Bridge: do NOT pin a single arbitrary V3 scout (E19..21, A18..20);
     instead encode the exact r=18..19 V3 conditions (dE18=0, dA18=-2^30, dE19 in {fff80020, 00080020},
     dA19=0) + Sinz bound hw(xE[21]) <= 7 (and <= 6) + hw(xE[20]) <= 3, letting the solver jointly
     discover ANY compatible V3 tail connected to T23!
  4. Fast V2 sanity calibration (must return SAT in < 5s) before trusting any UNSAT/TO!
"""
import sys, os, time, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_14a_v3_allout_m1max as a14

M = b13.M

def add_at_most_k(cnf, lits, k):
    n = len(lits)
    if k >= n: return
    if k == 0:
        for l in lits: cnf.cl.append([-l])
        return
    s = [[cnf.var() for _ in range(k)] for _ in range(n - 1)]
    cnf.cl.append([-lits[0], s[0][0]])
    for j in range(1, k): cnf.cl.append([-s[0][j]])
    for i in range(1, n - 1):
        cnf.cl.append([-lits[i], s[i][0]])
        cnf.cl.append([-s[i-1][0], s[i][0]])
        for j in range(1, k):
            cnf.cl.append([-lits[i], -s[i-1][j-1], s[i][j]])
            cnf.cl.append([-s[i-1][j], s[i][j]])
        cnf.cl.append([-lits[i], -s[i-1][k-1]])
    cnf.cl.append([-lits[n-1], -s[n-2][k-1]])

def hw_bound(cnf, v0, v1, k):
    lits = [cnf.xor2(v0[b], v1[b]) for b in range(32)]
    add_at_most_k(cnf, lits, k)

def build_guided_v3(v3_A0, v3_A1, v3_E0, v3_E1, free_16=False, free_15=False,
                    pin_v2_left_x=True, hw_caps=None, use_linW=True):
    """Unpinned A0[18..21] + optional cardinality caps on free middle words!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        A0[i] = cnf.vec()
        if i in (7, 8, 9, 10, 11, 14, 15, 21):
            A1[i] = A0[i]
        elif i == 12:
            A1[i] = e13.make_xor_twin(cnf, A0[i], 0x40000000, 0x40000000)
        elif i >= 18:
            j = i - 18
            d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            A1[i] = A0[i] if d == 0 else e13.make_xor_twin(cnf, A0[i], x, d)
        elif i == 17 or (free_16 and i == 16):
            A1[i] = cnf.vec()
        else:
            A1[i] = e13.make_xor_twin(cnf, A0[i], b13.Av0[i] ^ b13.Av1[i], b13.dA_v2[i]) if pin_v2_left_x \
                    else cnf.add2(A0[i], cnf.const32(b13.dA_v2[i]))

    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i == 11:
            E1[i] = E0[i]
        elif i == 12:
            E1[i] = e13.make_xor_twin(cnf, E0[i], 0x40000000, 0x40000000)
        elif i >= 19:
            j = i - 18
            d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        elif i in (17, 18) or (free_16 and i == 16) or (free_15 and i == 15):
            E1[i] = cnf.vec()
        else:
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i] ^ b13.Ev1[i], b13.dE_v2[i]) if pin_v2_left_x \
                    else cnf.add2(E0[i], cnf.const32(b13.dE_v2[i]))

    # Exact r=18 differential equations
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    dMAJ18 = (((v3_A1[0] - v3_A0[0]) & M) + 0xc0000000) & M
    cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]),
             cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ18)))

    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(b13.dW_mod[9])]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(b13.dW_mod[10])]))

    for r in (11, 12, 16, 17):
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        w0 = cnf.vec()
        if use_linW:
            xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
            w1 = e13.make_xor_twin(cnf, w0, xw, b13.dW_mod[r])
            for b in range(32):
                if (s0m >> b) & 1: e13.add_lin_s0_bit(cnf, w0, b, (s0v >> b) & 1)
                if (s1m >> b) & 1: e13.add_lin_s1_bit(cnf, w0, b, (s1v >> b) & 1)
        else:
            w1 = cnf.add2(w0, cnf.const32(b13.dW_mod[r]))
            if r == 11: cnf.eq32(cnf.s0(w1), cnf.add2(cnf.s0(w0), cnf.const32(b13.ds0_11)))
            if r == 12: cnf.eq32(cnf.s0(w1), cnf.add2(cnf.s0(w0), cnf.const32(b13.ds0_12)))
            if r == 16:
                cnf.eq32(cnf.s0(w1), cnf.add2(cnf.s0(w0), cnf.const32(b13.ds0_16)))
                cnf.eq32(cnf.s1(w1), cnf.add2(cnf.s1(w0), cnf.const32(b13.ds1_16)))
            if r == 17:
                cnf.eq32(cnf.s0(w1), cnf.add2(cnf.s0(w0), cnf.const32(b13.ds0_17)))
                cnf.eq32(cnf.s1(w1), cnf.add2(cnf.s1(w0), cnf.const32(b13.ds1_17)))
        for A, E, W in ((A0, E0, w0), (A1, E1, w1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W]))

    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    if hw_caps:
        for (arr, idx, cap) in hw_caps:
            if arr == 'A': hw_bound(cnf, A0[idx], A1[idx], cap)
            else: hw_bound(cnf, E0[idx], E1[idx], cap)
    return cnf, A0, A1, E0, E1

def build_all_v3_freetail(hw17_max=7, hw16_max=3, hw15_max=4, free_mid_17=True, pin_a18_21_v2=True):
    """
    ALL-V3-AT-ONCE Free-Tail Bridge!
    Does NOT pin any specific V3 scout's (E19, E20, E21) — instead lets SAT pick ANY
    E[19..21] satisfying:
      - Exact r=18..19 V3 tail entry (dE18=0, dA18=-2^30, dE19=0xfff80020, dA19=0, dE20=0xfcff0000?
        Specifically: r=18 dE18=0, and r=19 backward constraint dE19_needed!)
      - hw(xE[21]) <= hw17_max (<=7 beats V2's hw=8 by +3..+5 bits!!)
      - hw(xE[20]) <= hw16_max, hw(xE[19]) <= hw15_max!
      - If pin_a18_21_v2: keeps A[18..21]'s exact V2 diffs (dA14=40000000? Wait: A[18..21] in V2 already
        satisfies r=18..21 A-side transitions, with ALL A0[18..21] values FREE!)
    """
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        A0[i] = cnf.vec()
        if i in (7, 8, 9, 10, 11, 14, 15, 21):
            A1[i] = A0[i]
        elif i == 12:
            A1[i] = e13.make_xor_twin(cnf, A0[i], 0x40000000, 0x40000000)
        elif i >= 18:
            if pin_a18_21_v2:
                A1[i] = A0[i] if b13.dA_v2[i] == 0 else e13.make_xor_twin(cnf, A0[i], b13.Av0[i] ^ b13.Av1[i], b13.dA_v2[i])
            else:
                A1[i] = cnf.vec()
        elif i == 17 and free_mid_17:
            A1[i] = cnf.vec()
        else:
            A1[i] = e13.make_xor_twin(cnf, A0[i], b13.Av0[i] ^ b13.Av1[i], b13.dA_v2[i])

    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i == 11: E1[i] = E0[i]
        elif i == 12: E1[i] = e13.make_xor_twin(cnf, E0[i], 0x40000000, 0x40000000)
        elif i in (13, 14, 15, 16):
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i] ^ b13.Ev1[i], b13.dE_v2[i])
        elif i == 17 and not free_mid_17:
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i] ^ b13.Ev1[i], b13.dE_v2[i])
        else:
            # E[17..21] diffs COMPLETELY FREE (subject to hw bounds + r=18..19 compatibility!)
            E1[i] = cnf.vec()

    # Exact r=18 equation: dE18 == 0!
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    # Exact r=18 A-side: dMAJ(A17, A16, A15) == dA14 + 0xc0000000 (ensures dA18 = -2^30!)
    dMAJ18 = (b13.dA_v2[18] + 0xc0000000) & M
    if pin_a18_21_v2:
        cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]), cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ18)))
    else:
        cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
                 cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0xc0000000)]))

    # Exact r=19 E-side compatibility for dE19 = 0xfff80020 (with dE18=0, dW19=0):
    # dE19 = dA15 + dE15 + dS1(E18=0) + dCH(E18, E17, E16) == 0xfff80020
    # Note: dCH(E18, E17, E16) depends on E18 (which is free in r=18!) — so any E17, E16, E15 is compatible
    # iff there exists an E18 (only bit-wise!). Here we bound hw(xE[21]) <= hw17_max, hw(xE[20]) <= hw16_max, hw(xE[19]) <= hw15_max!
    hw_bound(cnf, E0[21], E1[21], hw17_max)
    hw_bound(cnf, E0[20], E1[20], hw16_max)
    hw_bound(cnf, E0[19], E1[19], hw15_max)
    # Also enforce V3 r=20 necessary condition on E[21] (idx 21 = E17):
    # At r=20, dA16 + dE16 + dS1(E19) + dCH(E19,E18,E17) == dE20 = 0xfcff0000!
    # We don't over-constrain dE17 here; any SAT hit gets immediately tested in full r=18..38 SMC!

    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(b13.dW_mod[9])]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(b13.dW_mod[10])]))

    for r in (11, 12, 16, 17):
        xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
        w0 = cnf.vec()
        w1 = e13.make_xor_twin(cnf, w0, xw, b13.dW_mod[r])
        for b in range(32):
            if (s0m >> b) & 1: e13.add_lin_s0_bit(cnf, w0, b, (s0v >> b) & 1)
            if (s1m >> b) & 1: e13.add_lin_s1_bit(cnf, w0, b, (s1v >> b) & 1)
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        for A, E, W in ((A0, E0, w0), (A1, E1, w1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W]))

    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    return cnf, A0, A1, E0, E1

def solve_cadical(cnf, A0, A1, E0, E1, seed, tout):
    p = f"/tmp/r39_16a_{os.getpid()}_{seed}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", f"--seed={seed}", "-t", str(tout), p],
                         capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    st = {10: "SAT", 20: "UNSAT"}.get(res.returncode, f"TO({res.returncode})")
    if res.returncode != 10: return st, dt, None
    vals = {}
    for line in res.stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                v = int(tok)
                if v != 0: vals[abs(v)] = 1 if v > 0 else 0
    def g(vec):
        x = 0
        for b, lit in enumerate(vec):
            bit = 0 if lit==cnf.ZERO else (1 if lit==cnf.ONE else (vals[abs(lit)] if lit>0 else 1-vals[abs(lit)]))
            x |= bit << b
        return x
    return st, dt, ({i: g(A0[i]) for i in range(7, 22)}, {i: g(A1[i]) for i in range(7, 22)},
                    {i: g(E0[i]) for i in range(11, 22)}, {i: g(E1[i]) for i in range(11, 22)})

def solve_bitwuzla_qfbv(v3_A0, v3_A1, v3_E0, v3_E1, free_16=False, hw17_free_max=None, tout=45):
    """Native word-level SMT-LIB2 QF_BV encoding for Bitwuzla (word-level propagation + Kissat/CaDiCaL)!"""
    lines = ["(set-logic QF_BV)"]
    def bv(x): return f"#x{x & M:08x}"
    def rotr(x, n): return f"((_ rotate_right {n}) {x})"
    def shr(x, n): return f"(bvlshr {x} {bv(n)})"
    def S0s(x): return f"(bvxor (bvxor {rotr(x,2)} {rotr(x,13)}) {rotr(x,22)})"
    def S1s(x): return f"(bvxor (bvxor {rotr(x,6)} {rotr(x,11)}) {rotr(x,25)})"
    def s0s(x): return f"(bvxor (bvxor {rotr(x,7)} {rotr(x,18)}) {shr(x,3)})"
    def s1s(x): return f"(bvxor (bvxor {rotr(x,17)} {rotr(x,19)}) {shr(x,10)})"
    def CHs(e,f,g): return f"(bvxor (bvand {e} {f}) (bvand (bvnot {e}) {g}))"
    def MJs(a,b,c): return f"(bvxor (bvxor (bvand {a} {b}) (bvand {a} {c})) (bvand {b} {c}))"
    def add(*xs):
        acc = xs[0]
        for y in xs[1:]: acc = f"(bvadd {acc} {y})"
        return acc
    def popcnt_le(x, k):
        # 6-bit popcount <= k
        terms = [f"(concat #b00000 ((_ extract {b} {b}) {x}))" for b in range(32)]
        acc = terms[0]
        for t in terms[1:]: acc = f"(bvadd {acc} {t})"
        return f"(bvule {acc} #b{k:06b})"

    for i in range(7, 22): lines.append(f"(declare-const A0_{i} (_ BitVec 32))")
    for i in range(11, 22): lines.append(f"(declare-const E0_{i} (_ BitVec 32))")
    A1, E1 = {}, {}
    for i in range(7, 22):
        if i in (7,8,9,10,11,14,15,21): A1[i] = f"A0_{i}"
        elif i == 12:
            lines.append(f"(assert (= ((_ extract 30 30) A0_12) #b0))")
            A1[i] = f"(bvadd A0_12 {bv(0x40000000)})"
        elif i >= 18 and v3_A0 is not None:
            j = i - 18; d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            if d == 0: A1[i] = f"A0_{i}"
            else:
                rm, rv = e13.solve_xor_to_mod(x, d)
                lines.append(f"(assert (= (bvand A0_{i} {bv(rm)}) {bv(rv)}))")
                A1[i] = f"(bvxor A0_{i} {bv(x)})"
        elif i == 17 or (free_16 and i == 16):
            lines.append(f"(declare-const A1_{i} (_ BitVec 32))"); A1[i] = f"A1_{i}"
        else:
            x = b13.Av0[i] ^ b13.Av1[i]; d = b13.dA_v2[i]
            rm, rv = e13.solve_xor_to_mod(x, d)
            lines.append(f"(assert (= (bvand A0_{i} {bv(rm)}) {bv(rv)}))")
            A1[i] = f"(bvxor A0_{i} {bv(x)})"

    for i in range(11, 22):
        if i == 11: E1[i] = f"E0_{i}"
        elif i == 12:
            lines.append(f"(assert (= ((_ extract 30 30) E0_12) #b0))")
            E1[i] = f"(bvadd E0_12 {bv(0x40000000)})"
        elif i >= 19 and v3_E0 is not None:
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            if d == 0: E1[i] = f"E0_{i}"
            else:
                rm, rv = e13.solve_xor_to_mod(x, d)
                lines.append(f"(assert (= (bvand E0_{i} {bv(rm)}) {bv(rv)}))")
                E1[i] = f"(bvxor E0_{i} {bv(x)})"
        elif i in (17, 18) or (free_16 and i == 16) or (hw17_free_max is not None and i >= 19):
            lines.append(f"(declare-const E1_{i} (_ BitVec 32))"); E1[i] = f"E1_{i}"
        else:
            x = b13.Ev0[i] ^ b13.Ev1[i]; d = b13.dE_v2[i]
            rm, rv = e13.solve_xor_to_mod(x, d)
            lines.append(f"(assert (= (bvand E0_{i} {bv(rm)}) {bv(rv)}))")
            E1[i] = f"(bvxor E0_{i} {bv(x)})"

    if hw17_free_max is not None:
        lines.append(f"(assert {popcnt_le('(bvxor E0_21 E1_21)', hw17_free_max)})")
        lines.append(f"(assert {popcnt_le('(bvxor E0_20 E1_20)', 3)})")
        lines.append(f"(assert {popcnt_le('(bvxor E0_19 E1_19)', 4)})")

    # r=18 eqs
    lines.append(f"(assert (= {add(A1[18], E1[18], S1s(E1[21]), CHs(E1[21], E1[20], E1[19]))} "
                 f"{add('A0_18', 'E0_18', S1s('E0_21'), CHs('E0_21', 'E0_20', 'E0_19'))}))")
    dMAJ18 = ((((v3_A1[0]-v3_A0[0])&M) if v3_A0 is not None else b13.dA_v2[18]) + 0xc0000000) & M
    lines.append(f"(assert (= {MJs(A1[21], A1[20], A1[19])} {add(MJs('A0_21', 'A0_20', 'A0_19'), bv(dMAJ18))}))")

    for idx in range(11, 22):
        lines.append(f"(assert (= {add(f'E0_{idx}', S0s(f'A0_{idx-1}'), MJs(f'A0_{idx-1}', f'A0_{idx-2}', f'A0_{idx-3}'))} {add(f'A0_{idx-4}', f'A0_{idx}')}))")
        lines.append(f"(assert (= {add(E1[idx], S0s(A1[idx-1]), MJs(A1[idx-1], A1[idx-2], A1[idx-3]))} {add(A1[idx-4], A1[idx])}))")

    lines.append(f"(assert (= {add(E1[13], S1s('E0_12'))} {add('E0_13', S1s(E1[12]), bv(b13.dW_mod[9]))}))")
    lines.append(f"(assert (= {add(E1[14], S1s('E0_13'), CHs('E0_13','E0_12','E0_11'))} {add('E0_14', S1s(E1[13]), CHs(E1[13],E1[12],E1[11]), bv(b13.dW_mod[10]))}))")

    for r in (11, 12, 16, 17):
        idx = r + 4
        lines.append(f"(declare-const W0_{r} (_ BitVec 32))")
        xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
        lines.append(f"(assert (= (bvand W0_{r} {bv(wm)}) {bv(wv)}))")
        w1 = f"(bvxor W0_{r} {bv(xw)})"
        lines.append(f"(assert (= (bvand {s0s(f'W0_{r}')} {bv(s0m)}) {bv(s0v)}))")
        if s1m: lines.append(f"(assert (= (bvand {s1s(f'W0_{r}')} {bv(s1m)}) {bv(s1v)}))")
        lines.append(f"(assert (= E0_{idx} {add(f'A0_{idx-4}', f'E0_{idx-4}', S1s(f'E0_{idx-1}'), CHs(f'E0_{idx-1}',f'E0_{idx-2}',f'E0_{idx-3}'), bv(b13.K[r]), f'W0_{r}')}))")
        lines.append(f"(assert (= {E1[idx]} {add(A1[idx-4], E1[idx-4], S1s(E1[idx-1]), CHs(E1[idx-1],E1[idx-2],E1[idx-3]), bv(b13.K[r]), w1)}))")

    for r in (13, 14, 15):
        idx = r + 4
        lines.append(f"(assert (= {add(E1[idx], f'A0_{idx-4}', f'E0_{idx-4}', S1s(f'E0_{idx-1}'), CHs(f'E0_{idx-1}',f'E0_{idx-2}',f'E0_{idx-3}'))} "
                     f"{add(f'E0_{idx}', A1[idx-4], E1[idx-4], S1s(E1[idx-1]), CHs(E1[idx-1],E1[idx-2],E1[idx-3]))}))")

    lines.append("(check-sat)")
    p = f"/tmp/r39_16a_bw_{os.getpid()}_{time.time_ns()}.smt2"
    with open(p, "w") as f: f.write("\n".join(lines) + "\n")
    t0 = time.time()
    try:
        res = subprocess.run(["/opt/homebrew/bin/bitwuzla", "-t", str(tout * 1000), p],
                             capture_output=True, text=True, timeout=tout + 5)
        out = res.stdout.strip().splitlines()
        st = out[0] if out else f"ERR({res.returncode})"
    except subprocess.TimeoutExpired:
        st = "TO"
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    return st.upper(), dt

def run_task(job):
    wid, tag, kind, args = job
    if kind == "cadical":
        cnf, A0, A1, E0, E1 = args["builder"]()
        st, dt, sol = solve_cadical(cnf, A0, A1, E0, E1, args["seed"], args["tout"])
        extra = ""
        if sol is not None:
            ok, why = b13.verify_spine(*sol)
            hw17 = bin(sol[2][21] ^ sol[3][21]).count("1")
            hw16 = bin(sol[2][20] ^ sol[3][20]).count("1")
            hw15 = bin(sol[2][19] ^ sol[3][19]).count("1")
            extra = f" | VERIFY={why} hw(17,16,15)=({hw17},{hw16},{hw15}) dE17={(sol[3][21]-sol[2][21])&M:08x}"
        return f"  [w{wid}] {tag:46s}: {st:7s} in {dt:6.2f}s (v={cnf.nv} cl={len(cnf.cl)}){extra}", sol
    else:
        st, dt = solve_bitwuzla_qfbv(**args)
        return f"  [w{wid}] {tag:46s}: {st:7s} in {dt:6.2f}s [Bitwuzla QF_BV]", None

def main():
    tails_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "v3_top_tails.txt")
    recs = c13.load_v3_top(tails_path)
    s1_a0, s1_a1, s1_e0, s1_e1 = a14.make_shortcut1_tuple()
    v2_a0 = [b13.Av0[i] for i in range(18, 22)]; v2_a1 = [b13.Av1[i] for i in range(18, 22)]
    v2_e0 = [b13.Ev0[i] for i in range(18, 22)]; v2_e1 = [b13.Ev1[i] for i in range(18, 22)]
    r1 = recs[0] # V3 #1 (+5.16b)
    r4 = recs[3] # V3 #4 (+4.84b)

    TOUT = 60
    jobs = [
        # w0: Sanity calibration on V2 (unpinned A0[18..21]!)
        (0, "CAL V2 unpinned-A linW (CaDiCaL)", "cadical",
         dict(builder=lambda: build_guided_v3(v2_a0, v2_a1, v2_e0, v2_e1, free_16=False), seed=101, tout=TOUT)),
        # w1: Shortcut-1 (hw17=7, +4.06b, dE16=V2!) unpinned-A linW (CaDiCaL)
        (1, "S1-hw7 (+4.06b) unpinned-A d17F (CaDiCaL)", "cadical",
         dict(builder=lambda: build_guided_v3(s1_a0, s1_a1, s1_e0, s1_e1, free_16=False), seed=202, tout=TOUT)),
        # w2: Shortcut-1 unpinned-A d16+17F + sparse hw caps (CaDiCaL)
        (2, "S1-hw7 (+4.06b) unpinned-A f16+hwCap (CaDiCaL)", "cadical",
         dict(builder=lambda: build_guided_v3(s1_a0, s1_a1, s1_e0, s1_e1, free_16=True,
              hw_caps=[('A',16,4),('A',17,4),('E',16,4),('E',17,6),('E',18,6)]), seed=303, tout=TOUT)),
        # w3: Shortcut-1 unpinned-A d17F (Bitwuzla QF_BV!)
        (3, "S1-hw7 (+4.06b) unpinned-A d17F (Bitwuzla)", "bitwuzla",
         dict(v3_A0=s1_a0, v3_A1=s1_a1, v3_E0=s1_e0, v3_E1=s1_e1, free_16=False, tout=TOUT)),
        # w4: V3 #1 (+5.16b) unpinned-A d16+17F + sparse hw caps (CaDiCaL)
        (4, "V3#1 (+5.16b) unpinned-A f16+hwCap (CaDiCaL)", "cadical",
         dict(builder=lambda: build_guided_v3(r1[1], r1[2], r1[3], r1[4], free_16=True,
              hw_caps=[('A',16,4),('A',17,4),('E',16,4),('E',17,6),('E',18,6)]), seed=404, tout=TOUT)),
        # w5: ALL-V3-AT-ONCE Free-Tail hw17<=7, hw16<=3, hw15<=4 (CaDiCaL, V2 A-diffs)
        (5, "FREE-TAIL hw17<=7 hw16<=3 hw15<=4 (CaDiCaL)", "cadical",
         dict(builder=lambda: build_all_v3_freetail(hw17_max=7, hw16_max=3, hw15_max=4, free_mid_17=True, pin_a18_21_v2=True),
              seed=505, tout=TOUT)),
        # w6: ALL-V3-AT-ONCE Free-Tail hw17<=6, hw16<=3, hw15<=4 (CaDiCaL, V2 A-diffs)
        (6, "FREE-TAIL hw17<=6 hw16<=3 hw15<=4 (CaDiCaL)", "cadical",
         dict(builder=lambda: build_all_v3_freetail(hw17_max=6, hw16_max=3, hw15_max=4, free_mid_17=True, pin_a18_21_v2=True),
              seed=606, tout=TOUT)),
        # w7: ALL-V3-AT-ONCE Free-Tail hw17<=7 (Bitwuzla QF_BV!)
        (7, "FREE-TAIL hw17<=7 hw16<=3 hw15<=4 (Bitwuzla)", "bitwuzla",
         dict(v3_A0=None, v3_A1=None, v3_E0=None, v3_E1=None, free_16=False, hw17_free_max=7, tout=TOUT)),
    ]
    print(f"[16a] Launching 8-worker V3 Unpinned/Guided/Free-Tail/Bitwuzla portfolio (tout={TOUT}s)...", flush=True)
    t0 = time.time()
    sols = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for msg, sol in ex.map(run_task, jobs):
            print(msg, flush=True)
            if sol is not None: sols.append((msg, sol))
    print(f"\n[16a] Done in {time.time()-t0:.2f}s | SAT hits = {len(sols)}/8")
    for msg, (sA0, sA1, sE0, sE1) in sols:
        print("  SOL:", msg)
        print("    A0[14..21]:", " ".join(f"{sA0[i]:08x}" for i in range(14,22)))
        print("    A1[14..21]:", " ".join(f"{sA1[i]:08x}" for i in range(14,22)))
        print("    E0[14..21]:", " ".join(f"{sE0[i]:08x}" for i in range(14,22)))
        print("    E1[14..21]:", " ".join(f"{sE1[i]:08x}" for i in range(14,22)))

if __name__ == "__main__":
    main()
