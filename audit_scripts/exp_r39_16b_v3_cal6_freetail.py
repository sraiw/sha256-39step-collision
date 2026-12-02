#!/usr/bin/env python3
"""
exp_r39_16b_v3_cal6_freetail.py — Fixed-A[18..21]=V2 All-V3-At-Once Free-Tail + CMS5-XOR + Bitwuzla!

Key diagnostic from 16a:
  Unpinning A0[18..21] made even known-SAT V2 time out (>60s) by activating 4 extra nonlinear S0+MAJ adders.
  Keeping A[18..21] = V2 FIXED keeps the solver inside the fast [cal6] regime (where V2 solves in seconds!).

Tests on A[18..21] = V2 FIXED:
  w0: CAL V2 baseline (W_LIN, d[17]+dE[18] free) — verifies fast SAT calibration!
  w1: ALL-V3-AT-ONCE Free-Tail hw(xE[21])<=7, hw(xE[20])<=3, hw(xE[19])<=4 (dE18=0, d[17] free, CaDiCaL)
  w2: ALL-V3-AT-ONCE Free-Tail hw(xE[21])<=7, hw(xE[20])<=3, hw(xE[19])<=4 (d[16,17] free + hw caps, CaDiCaL)
  w3: ALL-V3-AT-ONCE Free-Tail hw(xE[21])<=6, hw(xE[20])<=3, hw(xE[19])<=4 (d[16,17] free + hw caps, CaDiCaL)
  w4: ALL-V3-AT-ONCE Free-Tail hw(xE[21])<=7, EXACT r=18..20 V3 equations (dE18=0, dE19=fff80020, dE20=fcff0000!)
  w5: ALL-V3-AT-ONCE Free-Tail hw(xE[21])<=7 (d[17] free, exact r=18..20 V3, Bitwuzla QF_BV!)
  w6: CAL V2 baseline in CryptoMiniSat5 (pycryptosat) + native XOR clauses check
  w7: ALL-V3-AT-ONCE Free-Tail hw(xE[21])<=7 (d[16,17] free, unconstrained W16/W17 carries, CaDiCaL)
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_16a_v3_unpinned_bridge as a16

M = b13.M

def build_cal6_freetail(hw17_max=7, hw16_max=3, hw15_max=4, free_16=False,
                        use_linW=True, enforce_r19_20=False, v2_control=False, hw_mid_caps=False):
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        if i >= 18:
            A0[i] = cnf.const32(b13.Av0[i]); A1[i] = cnf.const32(b13.Av1[i])
        else:
            A0[i] = cnf.vec()
            if i in (7, 8, 9, 10, 11, 14, 15):
                A1[i] = A0[i]
            elif i == 12:
                A1[i] = e13.make_xor_twin(cnf, A0[i], 0x40000000, 0x40000000)
            elif i == 17 or (free_16 and i == 16):
                A1[i] = cnf.vec()
            else:
                A1[i] = e13.make_xor_twin(cnf, A0[i], b13.Av0[i] ^ b13.Av1[i], b13.dA_v2[i])

    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i == 11: E1[i] = E0[i]
        elif i == 12: E1[i] = e13.make_xor_twin(cnf, E0[i], 0x40000000, 0x40000000)
        elif i in (13, 14, 15):
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i] ^ b13.Ev1[i], b13.dE_v2[i])
        elif i == 16 and not free_16:
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i] ^ b13.Ev1[i], b13.dE_v2[i])
        elif v2_control and i >= 19:
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i] ^ b13.Ev1[i], b13.dE_v2[i])
        else:
            E1[i] = cnf.vec()

    # Exact r=18 equation: dE18 == 0!
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))

    if not v2_control:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
        a16.hw_bound(cnf, E0[20], E1[20], hw16_max)
        a16.hw_bound(cnf, E0[19], E1[19], hw15_max)
        if hw_mid_caps:
            a16.hw_bound(cnf, A0[17], A1[17], 8)
            a16.hw_bound(cnf, E0[17], E1[17], 8)
            a16.hw_bound(cnf, E0[18], E1[18], 8)
            if free_16:
                a16.hw_bound(cnf, A0[16], A1[16], 4)
                a16.hw_bound(cnf, E0[16], E1[16], 4)

    if enforce_r19_20:
        # Enforce existence of E18 (idx=22, dE22=0) and E19 (idx=23, dE23=0xfff80020, xE23=0x00080020)
        # such that r=19 gives dE19=0xfff80020 and r=20 gives dE20=0xfcff0000!
        E0_22 = cnf.vec(); E1_22 = E0_22 # dE18 = 0
        E0_23 = cnf.vec(); E1_23 = e13.make_xor_twin(cnf, E0_23, 0x00080020, 0xfff80020)
        # r=19: dA15 + dE15 + dS1(E18=0) + dCH(E18, E17, E16) == dE19 (0xfff80020)
        cnf.eq32(cnf.add_many([A1[19], E1[19], cnf.CH(E1_22, E1[21], E1[20])]),
                 cnf.add_many([A0[19], E0[19], cnf.CH(E0_22, E0[21], E0[20]), cnf.const32(0xfff80020)]))
        # r=20: dA16 + dE16 + dS1(E19) + dCH(E19, E18, E17) == dE20 (0xfcff0000)
        cnf.eq32(cnf.add_many([A1[20], E1[20], cnf.S1(E1_23), cnf.CH(E1_23, E1_22, E1[21])]),
                 cnf.add_many([A0[20], E0[20], cnf.S1(E0_23), cnf.CH(E0_23, E0_22, E0[21]), cnf.const32(0xfcff0000)]))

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

    return cnf, A0, A1, E0, E1

def solve_cms5(cnf, A0, A1, E0, E1, tout):
    import pycryptosat
    t0 = time.time()
    s = pycryptosat.Solver(threads=1, time_limit=tout)
    for c in cnf.cl: s.add_clause(c)
    sat, sol = s.solve()
    dt = time.time() - t0
    if sat is None: return "TO", dt, None
    if not sat: return "UNSAT", dt, None
    def g(vec):
        x = 0
        for b, lit in enumerate(vec):
            bit = 0 if lit==cnf.ZERO else (1 if lit==cnf.ONE else (int(sol[abs(lit)]) if lit>0 else 1-int(sol[abs(lit)])))
            x |= bit << b
        return x
    return "SAT", dt, ({i: g(A0[i]) for i in range(7, 22)}, {i: g(A1[i]) for i in range(7, 22)},
                       {i: g(E0[i]) for i in range(11, 22)}, {i: g(E1[i]) for i in range(11, 22)})

def run_job(job):
    wid, tag, solver, kw, seed, tout = job
    cnf, A0, A1, E0, E1 = build_cal6_freetail(**kw)
    if solver == "cadical":
        st, dt, sol = a16.solve_cadical(cnf, A0, A1, E0, E1, seed, tout)
    else:
        st, dt, sol = solve_cms5(cnf, A0, A1, E0, E1, tout)
    extra = ""
    if sol is not None:
        ok, why = b13.verify_spine(*sol)
        hw17 = bin(sol[2][21] ^ sol[3][21]).count("1")
        hw16 = bin(sol[2][20] ^ sol[3][20]).count("1")
        hw15 = bin(sol[2][19] ^ sol[3][19]).count("1")
        extra = f" | VERIFY={why} hw(17,16,15)=({hw17},{hw16},{hw15}) dE17={(sol[3][21]-sol[2][21])&M:08x} dE16={(sol[3][20]-sol[2][20])&M:08x}"
    return f"  [w{wid}] {tag:48s}: {st:6s} in {dt:6.2f}s (v={cnf.nv} cl={len(cnf.cl)}){extra}", sol

def main():
    TOUT = 75
    jobs = [
        (0, "CAL V2 [cal6] linW (CaDiCaL)",                    "cadical", dict(v2_control=True), 101, TOUT),
        (1, "CAL V2 [cal6] linW (CMS5)",                       "cms5",    dict(v2_control=True), 102, TOUT),
        (2, "FT hw17<=7 hw16<=3 hw15<=4 d17F (CaDiCaL)",       "cadical", dict(hw17_max=7, hw16_max=3, hw15_max=4, free_16=False), 202, TOUT),
        (3, "FT hw17<=7 + EXACT r19/20 V3 d17F (CaDiCaL)",     "cadical", dict(hw17_max=7, hw16_max=3, hw15_max=4, free_16=False, enforce_r19_20=True), 303, TOUT),
        (4, "FT hw17<=7 + EXACT r19/20 V3 f16+cap (CaDiCaL)",  "cadical", dict(hw17_max=7, hw16_max=3, hw15_max=4, free_16=True, enforce_r19_20=True, hw_mid_caps=True), 404, TOUT),
        (5, "FT hw17<=6 + EXACT r19/20 V3 f16+cap (CaDiCaL)",  "cadical", dict(hw17_max=6, hw16_max=3, hw15_max=4, free_16=True, enforce_r19_20=True, hw_mid_caps=True), 505, TOUT),
        (6, "FT hw17<=7 + EXACT r19/20 V3 d17F (CMS5)",        "cms5",    dict(hw17_max=7, hw16_max=3, hw15_max=4, free_16=False, enforce_r19_20=True), 606, TOUT),
        (7, "FT hw17<=7 + EXACT r19/20 V3 f16 nonlinW (CaD)",  "cadical", dict(hw17_max=7, hw16_max=3, hw15_max=4, free_16=True, enforce_r19_20=True, use_linW=False), 707, TOUT),
    ]
    print(f"[16b] Launching 8-worker Fixed-A_V2 Free-Tail V3 portfolio (CaDiCaL + CMS5, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    sols = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for msg, sol in ex.map(run_job, jobs):
            print(msg, flush=True)
            if sol is not None: sols.append((msg, sol))
    print(f"\n[16b] Done in {time.time()-t0:.2f}s | SAT hits = {len(sols)}/8")
    for msg, (sA0, sA1, sE0, sE1) in sols:
        print("  SOL:", msg)
        print("    E0[14..21]:", " ".join(f"{sE0[i]:08x}" for i in range(14,22)))
        print("    E1[14..21]:", " ".join(f"{sE1[i]:08x}" for i in range(14,22)))
        print("    A0[14..21]:", " ".join(f"{sA0[i]:08x}" for i in range(14,22)))
        print("    A1[14..21]:", " ".join(f"{sA1[i]:08x}" for i in range(14,22)))

if __name__ == "__main__":
    main()
