#!/usr/bin/env python3
"""
exp_r39_19d_rh_d16free.py — Decisive Test of d[16]-FREE (r=13..17 and r=12..17) into V3!
Based on 19c's X-ray finding:
  - Pinning A[16]=V2 (xA[16]=0x04c00000) + A[13..15]=V2 causes UNSAT via idx=17 link alone!
  - Dropping A[16] immediately removes the 4s UNSAT!
Here we test:
  1. Right-half r=13..17 with A[13..15], E[13..15] = V2, A[16], E[16] FREE (60s tout) on V3#1, S1-hw7, V3#4, ALL-V3 hw17<=7!
  2. Fix A[18..21] to a fresh Stage-A solution (where dA[16] is FREE, NOT pinned to 0x04c00000!) ->
     test r=13..17 (d[16] FREE) AND r=12..17 (exact r=12 W12 included!) — cuts clause count & nonlinear S0/MAJ in half!
  3. Also test ALL-V3 hw17<=7 with pin_x_mode=True on A[13..15], E[13..15] and d[16] FREE, fixA=V2!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_14a_v3_allout_m1max as a14
import exp_r39_16a_v3_unpinned_bridge as a16

M = b13.M

def harvest_stageA_free16(v3_tuple, seed=101):
    """Harvest concrete A[18..21] satisfying r=18 + links 18..21 with dA[14]=0, dA[15]=0, dA[16] FREE!"""
    v3_A0, v3_A1, v3_E0, v3_E1 = v3_tuple
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(14, 22):
        A0[i] = cnf.vec()
        if i in (14, 15, 21): A1[i] = A0[i]
        elif i >= 18:
            j = i - 18; d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            A1[i] = A0[i] if d == 0 else e13.make_xor_twin(cnf, A0[i], x, d)
        else:
            A1[i] = cnf.vec()
    for i in range(18, 22):
        E0[i] = cnf.vec()
        if i >= 19:
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        else:
            E1[i] = cnf.vec()
    # Exact r=18 eqs
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    dMAJ18 = (((v3_A1[0] - v3_A0[0]) & M) + 0xc0000000) & M
    cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]), cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ18)))
    for idx in range(18, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))
    # Optional low weight on dA[16] so it's easier for r=12!
    if seed != 101:
        a16.hw_bound(cnf, A0[16], A1[16], 10)
    p = f"/tmp/r39_19d_sA_{os.getpid()}_{seed}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", f"--seed={seed}", "-t", "10", p], capture_output=True, text=True)
    try: os.remove(p)
    except OSError: pass
    if res.returncode != 10: return None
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
    return [g(A0[i]) for i in range(18, 22)], [g(A1[i]) for i in range(18, 22)], (g(A1[16])-g(A0[16]))&M

def build_r12_or_13_to_17(specific_v3=None, fix_A18_21=None, include_r12=False,
                          pin_A_v2=(12,13,14,15), pin_E_v2=(12,13,14,15),
                          hw17_max=7, enforce_r19_20=False, pin_x_mode=True, hw16_cap=None):
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    start_i = 12 if include_r12 else 13
    for i in range(start_i, 22):
        if fix_A18_21 is not None and i >= 18:
            A0[i] = cnf.const32(fix_A18_21[0][i-18]); A1[i] = cnf.const32(fix_A18_21[1][i-18])
            continue
        A0[i] = cnf.vec()
        if i == 21:
            A1[i] = A0[i]
        elif i >= 18 and specific_v3 is not None:
            v3_A0, v3_A1, _, _ = specific_v3
            j = i - 18; d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            A1[i] = A0[i] if d == 0 else e13.make_xor_twin(cnf, A0[i], x, d)
        elif i in pin_A_v2:
            d = b13.dA_v2[i]; x = b13.Av0[i] ^ b13.Av1[i]
            if d == 0: A1[i] = A0[i]
            elif pin_x_mode: A1[i] = e13.make_xor_twin(cnf, A0[i], x, d)
            else: A1[i] = cnf.add2(A0[i], cnf.const32(d))
        else:
            A1[i] = cnf.vec()

    for i in range(start_i, 22):
        E0[i] = cnf.vec()
        if i >= 19 and specific_v3 is not None:
            _, _, v3_E0, v3_E1 = specific_v3
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        elif i in pin_E_v2:
            d = b13.dE_v2[i]; x = b13.Ev0[i] ^ b13.Ev1[i]
            if d == 0: E1[i] = E0[i]
            elif pin_x_mode: E1[i] = e13.make_xor_twin(cnf, E0[i], x, d)
            else: E1[i] = cnf.add2(E0[i], cnf.const32(d))
        else:
            E1[i] = cnf.vec()

    # r=18 eqs
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    if fix_A18_21 is None:
        cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
                 cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0xc0000000)]))

    if specific_v3 is None:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
        a16.hw_bound(cnf, E0[20], E1[20], 3)
        a16.hw_bound(cnf, E0[19], E1[19], 4)

    if enforce_r19_20:
        E0_22 = cnf.vec(); E1_22 = E0_22
        E0_23 = cnf.vec(); E1_23 = e13.make_xor_twin(cnf, E0_23, 0x00080020, 0xfff80020)
        cnf.eq32(cnf.add_many([A1[19], E1[19], cnf.CH(E1_22, E1[21], E1[20])]),
                 cnf.add_many([A0[19], E0[19], cnf.CH(E0_22, E0[21], E0[20]), cnf.const32(0xfff80020)]))
        cnf.eq32(cnf.add_many([A1[20], E1[20], cnf.S1(E1_23), cnf.CH(E1_23, E1_22, E1[21])]),
                 cnf.add_many([A0[20], E0[20], cnf.S1(E0_23), cnf.CH(E0_23, E0_22, E0[21]), cnf.const32(0xfcff0000)]))

    if hw16_cap is not None:
        a16.hw_bound(cnf, A0[16], A1[16], hw16_cap)
        a16.hw_bound(cnf, E0[16], E1[16], hw16_cap)

    link_start = 16 if include_r12 else 17
    for idx in range(link_start, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    w_rounds = (12, 16, 17) if include_r12 else (16, 17)
    for r in w_rounds:
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
        w0 = cnf.vec()
        w1 = e13.make_xor_twin(cnf, w0, xw, b13.dW_mod[r])
        for b in range(32):
            if (s0m >> b) & 1: e13.add_lin_s0_bit(cnf, w0, b, (s0v >> b) & 1)
            if (s1m >> b) & 1: e13.add_lin_s1_bit(cnf, w0, b, (s1v >> b) & 1)
        for A, E, W in ((A0, E0, w0), (A1, E1, w1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W]))

    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)
    return cnf, A0, A1, E0, E1

def run_job(job):
    wid, tag, builder, seed, tout = job
    cnf, A0, A1, E0, E1 = builder()
    p = f"/tmp/r39_19d_{os.getpid()}_{wid}.cnf"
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
        extra = (f" | hw17={hw17} dA16={(g(A1[16])-g(A0[16]))&M:08x} dE16={(g(E1[16])-g(E0[16]))&M:08x} "
                 f"dE17={(g(E1[21])-g(E0[21]))&M:08x}")
    return f"  [w{wid}] {tag:48s}: {st:6s} in {dt:6.2f}s (cl={len(cnf.cl)}){extra}"

def main():
    tails_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "v3_top_tails.txt")
    recs = c13.load_v3_top(tails_path)
    s1 = a14.make_shortcut1_tuple()
    r1 = (recs[0][1], recs[0][2], recs[0][3], recs[0][4])

    print("[19d] Harvesting Stage-A (dA16 FREE, hw<=6) for V3#1 and S1-hw7...", flush=True)
    sa_r1 = harvest_stageA_free16(r1, 101)
    sa_s1 = harvest_stageA_free16(s1, 202)
    print(f"  StageA V3#1: {None if sa_r1 is None else f'dA16={sa_r1[2]:08x}'}")
    print(f"  StageA S1  : {None if sa_s1 is None else f'dA16={sa_s1[2]:08x}'}")

    TOUT = 25
    jobs = [
        (0, "RH r13..17 V3#1 fixStageA d16FREE",
         lambda: build_r12_or_13_to_17(r1, sa_r1[:2] if sa_r1 else None, False, (13,14,15), (13,14,15)), 101, TOUT),
        (1, "RH r13..17 S1   fixStageA d16FREE",
         lambda: build_r12_or_13_to_17(s1, sa_s1[:2] if sa_s1 else None, False, (13,14,15), (13,14,15)), 202, TOUT),
        (2, "RH r12..17 V3#1 fixStageA d16FREE (with W12!)",
         lambda: build_r12_or_13_to_17(r1, sa_r1[:2] if sa_r1 else None, True,  (12,13,14,15), (12,13,14,15)), 303, TOUT),
        (3, "RH r12..17 S1   fixStageA d16FREE (with W12!)",
         lambda: build_r12_or_13_to_17(s1, sa_s1[:2] if sa_s1 else None, True,  (12,13,14,15), (12,13,14,15)), 404, TOUT),
        (4, "RH r13..17 V3#1 freeA d15+d16 FREE (E13..14=V2)",
         lambda: build_r12_or_13_to_17(r1, None,      False, (13,14), (13,14)), 505, TOUT),
        (5, "RH r13..17 S1   freeA d15+d16 FREE (E13..14=V2)",
         lambda: build_r12_or_13_to_17(s1, None,      False, (13,14), (13,14)), 606, TOUT),
        (6, "RH r13..17 V3#1 fixStageA d15+d16 FREE!",
         lambda: build_r12_or_13_to_17(r1, sa_r1[:2] if sa_r1 else None, False, (13,14), (13,14)), 707, TOUT),
        (7, "RH r13..17 ALL-V3 hw17<=7 r19/20 d15+d16 FREE!",
         lambda: build_r12_or_13_to_17(None, None,    False, (13,14), (13,14), hw17_max=7, enforce_r19_20=True), 808, TOUT),
    ]
    print(f"\n[19d] Launching 8 d16/d15-free probes (2 threads, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=2) as ex:
        for msg in ex.map(run_job, jobs):
            print(msg, flush=True)
    print(f"\n[19d] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
