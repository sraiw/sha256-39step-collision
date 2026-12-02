#!/usr/bin/env python3
"""
exp_r39_19q_s1_807_and_fixA_proof.py — TWO CRITICAL TESTS (4 Threads):
  1. Construct & test ALL `S1-807` tails: hw(xE17)=7, dE16=+0x00000100 (EXACT V2!), dE17 in 0x807... (EXACT V2 bit-23 sign!):
       - dE17 = 0x807c1c01 (x=0x80841c01)  [exact bit-23 sign flip of S1-hw7!]
       - dE17 = 0x807c1bff (x=0x80841c01)
       - dE17 = 0x807be401 (x=0x80841c01)
       - dE17 = 0x807be3ff (x=0x80841c01)
     First verifies exact r=18..21 compatibility in Python, then tests on V2's frontier (r17+links & FULL r13..17)!
  2. Universal `fixA=V2` + `A[13..16]=V2` + `r17+links17..21` + `r18..20` test for ALL hw(xE17)<=7
     across ALL 4 dE19 signs (fast ~23k-clause decider — if UNSAT, proves NO hw<=7 tail shares V2's A[13..21]!).
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_19o_push_19l15_and_807 as o19

M = b13.M

def make_s1_807_tails():
    """Construct all valid r=18..21 V3 tails with hw(xE17)=7, xE17=0x80841c01, dE17=0x807..., dE16=+0x100!"""
    # Check each of the 4 dE17 candidates with exact r=20,21 equations!
    # At r=21: dE17 = -(dS1(E20) + dCH(E20, E19, E18)), x20=0x03010000, dE20=0xfcff0000
    # S1(x20) bits: {0, 5, 10, 13, 14, 18, 19, 23, 31}. CH cancels 5, 19.
    # For 0x807c1c01 = -2^31 + 2^23 - 2^18 + 2^13 - 2^10 + 1 (Wait: 2^13-2^10 = 0x1c00 = +2^12+2^11+2^10!):
    #   +2^23 -> bit 23 = +1, -2^18 -> bit 18 = -1, +2^13 -> (+2^14 - 2^13), -2^10 -> bit 10 = -1, +1 -> bit 0 = +1!
    # For 0x807be401 = -2^31 + 2^23 - 2^18 - 2^13 + 2^10 + 1 (since -2^13+2^10 = -0x1c00!):
    #   bit 12,11,10 all -1 -> x17 = 0x80841c01!
    # At r=20: dE16 = -(dS1(E19) + dCH(E19, E18, E17)) = +0x100!
    #   S1(x19=0x00080020) = {31, 13, 12, 8}. With dE17 having bit 12 (+1 or -1) and bit 31, dCH cancels 31 and 12 (and 13-12=12)!
    # At r=19: dE15 = dE19 - dA15 - dCH(E18, E17, E16)!
    #   With dE19 in {0xfff80020, 0x00080020, 0xfff7ffe0, 0x0007ffe0}, dA15 = dE19 + dS0(A18) + dMAJ(A18,A17,A16)!
    #   Specifically, if dA14=0x40000000, dA15=0xeff5ff20 (or V2's dA15=0x0ff9ff20!), dA16=0xfcff0000, dA17=0!
    #   Wait: with V2's EXACT A[18..21] (dA14=3ffc0020, dA15=0ff9ff20, dA16=fcff0000, dA17=0) and dE19=0xfff80020:
    #     dE15 = 0xfff80020 - 0x0ff9ff20 - dCH(E18, E17, E16) = 0xeffe0100 - dCH(E18, E17, E16)!
    #     Choose E18[8]=0 (so CH picks E16 at bit 8 => +0x100!), and E18[18]=1 (picks E17 at bit 18 => -2^18? Wait: -2^18 is 0xfffc0000):
    #     0xeffe0100 - (+0x100) = 0xeffe0000 = -2^28 - 2^17 (hw=2!!)!
    #     OR with dA15 = 0xeff5ff20 (as in S1-hw7): dE19=0xfff80020 => dE15 = 0x10020100 - 0x100 = 0x10020000 (hw=2!)
    def pair_from(x, d):
        rhs = (x - d) & M
        assert (rhs & 1) == 0
        v0 = (rhs >> 1) & 0x7FFFFFFF
        v1 = (v0 + d) & M
        assert (v0 ^ v1) == x
        return v0, v1
    v2_a0 = [b13.Av0[i] for i in range(18, 22)]
    v2_a1 = [b13.Av1[i] for i in range(18, 22)]
    tails = []
    e16_0, e16_1 = pair_from(0x00000100, 0x00000100)
    # Using exact V2 A[18..21] diffs -> dE15 = 0xeffe0000 (x = 0x10020000, hw=2!)
    e15_0, e15_1 = pair_from(0x10020000, 0xeffe0000)
    for name, de17 in [
        ("S1-807a (807c1c01, dE16=+100, A=V2)", 0x807c1c01),
        ("S1-807b (807c1bff, dE16=+100, A=V2)", 0x807c1bff),
        ("S1-807c (807be401, dE16=+100, A=V2)", 0x807be401),
        ("S1-807d (807be3ff, dE16=+100, A=V2)", 0x807be3ff),
    ]:
        e17_0, e17_1 = pair_from(0x80841c01, de17)
        tails.append((name, (v2_a0, v2_a1, [0, e15_0, e16_0, e17_0], [0, e15_1, e16_1, e17_1])))
    return tails

def build_fixA_r17only(de19_val, hw17_max=7):
    """ONLY r17 + links 17..21 + r18..20 with fixA=V2 and A[13..16]=V2 (~23k clauses -> <2s decider!)."""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(13, 22):
        if i >= 18:
            A0[i] = cnf.const32(b13.Av0[i]); A1[i] = cnf.const32(b13.Av1[i])
        else:
            A0[i] = cnf.vec()
            if i in (14, 15): A1[i] = A0[i]
            elif i == 17: A1[i] = cnf.vec()
            else: A1[i] = e13.make_xor_twin(cnf, A0[i], b13.Av0[i]^b13.Av1[i], b13.dA_v2[i])
    for i in range(17, 22):
        E0[i] = cnf.vec(); E1[i] = cnf.vec()

    # r=18 eq
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    # r=19, 20 eqs
    E0_22 = cnf.vec(); E1_22 = E0_22
    E0_23 = cnf.vec(); E1_23 = e13.make_xor_twin(cnf, E0_23, 0x00080020, de19_val)
    cnf.eq32(cnf.add_many([A1[19], E1[19], cnf.CH(E1_22, E1[21], E1[20])]),
             cnf.add_many([A0[19], E0[19], cnf.CH(E0_22, E0[21], E0[20]), cnf.const32(de19_val)]))
    cnf.eq32(cnf.add_many([A1[20], E1[20], cnf.S1(E1_23), cnf.CH(E1_23, E1_22, E1[21])]),
             cnf.add_many([A0[20], E0[20], cnf.S1(E0_23), cnf.CH(E0_23, E0_22, E0[21]), cnf.const32(0xfcff0000)]))

    a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
    a16.hw_bound(cnf, E0[20], E1[20], 3)
    a16.hw_bound(cnf, E0[19], E1[19], 4)

    for idx in range(17, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # r=17 (W17 exact!)
    xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[17]
    w0 = cnf.vec(); w1 = e13.make_xor_twin(cnf, w0, xw, b13.dW_mod[17])
    for b in range(32):
        if (s0m >> b) & 1: e13.add_lin_s0_bit(cnf, w0, b, (s0v >> b) & 1)
        if (s1m >> b) & 1: e13.add_lin_s1_bit(cnf, w0, b, (s1v >> b) & 1)
    Kr = cnf.const32(b13.K[17])
    for A, E, W in ((A0, E0, w0), (A1, E1, w1)):
        cnf.eq32(E[21], cnf.add_many([A[17], E[17], cnf.S1(E[20]), cnf.CH(E[20], E[19], E[18]), Kr, W]))
    return cnf, A0, A1, E0, E1

def run_job(job):
    wid, tag, builder, seed, tout = job
    cnf, A0, A1, E0, E1 = builder()
    p = f"/tmp/r39_19q_{os.getpid()}_{wid}.cnf"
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
    extra = ""
    if res.returncode == 10:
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
        hw17 = bin(g(E0[21])^g(E1[21])).count("1")
        extra = f" | hw17={hw17} dE17={(g(E1[21])-g(E0[21]))&M:08x} dE16={(g(E1[20])-g(E0[20]))&M:08x} dE15={(g(E1[19])-g(E0[19]))&M:08x} dE14={(g(E1[18])-g(E0[18]))&M:08x}"
    return f"  [w{wid:2d}] {tag:48s}: {st:6s} in {dt:6.2f}s (cl={len(cnf.cl)}){extra}"

def main():
    s1_807s = make_s1_807_tails()
    v2_a0 = [b13.Av0[i] for i in range(18, 22)]; v2_a1 = [b13.Av1[i] for i in range(18, 22)]
    TOUT = 20
    jobs = [
        # Universal fixA=V2 r17+links+r18..20 hw17<=7 across ALL 4 dE19 signs!
        (0,  "UNIV fixA=V2 r17+links+r18..20 hw17<=7 fff8",    lambda: build_fixA_r17only(0xfff80020, 7), 101, TOUT),
        (1,  "UNIV fixA=V2 r17+links+r18..20 hw17<=7 0008",    lambda: build_fixA_r17only(0x00080020, 7), 102, TOUT),
        (2,  "UNIV fixA=V2 r17+links+r18..20 hw17<=7 0007",    lambda: build_fixA_r17only(0x0007ffe0, 7), 103, TOUT),
        (3,  "UNIV fixA=V2 r17+links+r18..20 hw17<=7 fff7",    lambda: build_fixA_r17only(0xfff7ffe0, 7), 104, TOUT),
    ]
    wid = 4
    for name, tup in s1_807s:
        jobs.append((wid, f"{name} fixA r17+links", lambda t=tup: o19.build_custom(t, (v2_a0, v2_a1), (17,), False, False), 200+wid, TOUT)); wid += 1
        jobs.append((wid, f"{name} freeA r17+links", lambda t=tup: o19.build_custom(t, None, (17,), False, False), 300+wid, TOUT)); wid += 1

    print(f"[19q] Launching 12 jobs (4 universal fixA=V2 + 8 S1-807 tests, 4 threads, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg in ex.map(run_job, jobs):
            print(msg, flush=True)
    print(f"\n[19q] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
