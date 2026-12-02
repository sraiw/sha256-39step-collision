#!/usr/bin/env python3
"""
exp_r39_19o_push_19l15_and_807.py — ALL-OUT PUSH ON 19l#15 (+4.72b) & 0x807... hw17=6/7 TAILS!
19n[w11] just cracked r17+links17..21 on V2's exact A[13..16] for 19l#15 (+4.72b, hw17=7, hw14=3, dE17=807c2421)
in 13.47s -> concrete A0[18..21] = 11c4765c 1832e704 de956375 32a0bf1d!

Now we test:
  1. 19l#15 with its EXACT SAT A[18..21] (and also with free A[18..21]!) on:
     - r16,17 + links 17..21
     - FULL r=13..17 (V2 A[13..16], E[13..16])
     - FULL r=8..17 (exact 10-round T23 spine!)
  2. Harvest SAT A[18..21] (r17+links, tout=35s) for hw17=6 0x807... tails:
     - 19l#06 (hw17=6, hw14=4, dE17=807c1c01, +4.77b!)
     - 19l#04 (hw17=6, hw14=4, dE17=807c2401, +4.42b!)
     - top#03 (hw17=6, +4.84b!), top#04 (+4.84b!), fixA#02 (+4.98b!)
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13e_v3_linearW_connect_m1max as e13

M = b13.M

def build_custom(v3_tuple, fix_A=None, rounds_E=(13,14,15,16,17), full_8_17=False,
                 pin_e14=True, free_e16=False, pin_v2_left_x=True):
    v3_A0, v3_A1, v3_E0, v3_E1 = v3_tuple
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    start_a = 7 if full_8_17 else 13
    start_e = 11 if full_8_17 else 13

    for i in range(start_a, 22):
        if fix_A is not None and i >= 18:
            A0[i] = cnf.const32(fix_A[0][i-18]); A1[i] = cnf.const32(fix_A[1][i-18])
            continue
        A0[i] = cnf.vec()
        if i <= 11 or i in (14, 15, 21): A1[i] = A0[i]
        elif i == 12: A1[i] = e13.make_xor_twin(cnf, A0[i], 0x40000000, 0x40000000)
        elif i >= 18:
            j = i - 18; d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            A1[i] = A0[i] if d == 0 else e13.make_xor_twin(cnf, A0[i], x, d)
        elif i == 17:
            A1[i] = cnf.vec()
        else:
            d = b13.dA_v2[i]; x = b13.Av0[i] ^ b13.Av1[i]
            A1[i] = e13.make_xor_twin(cnf, A0[i], x, d) if pin_v2_left_x else cnf.add2(A0[i], cnf.const32(d))

    for i in range(start_e, 22):
        E0[i] = cnf.vec()
        if i == 11: E1[i] = E0[i]
        elif i == 12: E1[i] = e13.make_xor_twin(cnf, E0[i], 0x40000000, 0x40000000)
        elif i >= 19 or (pin_e14 and i == 18):
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        elif i in (17, 18) or (free_e16 and i == 16):
            E1[i] = cnf.vec()
        else:
            d = b13.dE_v2[i]; x = b13.Ev0[i] ^ b13.Ev1[i]
            E1[i] = e13.make_xor_twin(cnf, E0[i], x, d) if pin_v2_left_x else cnf.add2(E0[i], cnf.const32(d))

    # Exact r=18 eqs
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    if fix_A is None:
        dMAJ18 = (((v3_A1[0] - v3_A0[0]) & M) + 0xc0000000) & M
        cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]), cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ18)))

    link_start = 11 if full_8_17 else 17
    for idx in range(link_start, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    if full_8_17:
        cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(b13.dW_mod[9])]))
        cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
                 cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(b13.dW_mod[10])]))
        w_rounds = (11, 12, 16, 17)
        e0_rounds = (13, 14, 15)
    else:
        w_rounds = tuple(r for r in (16, 17) if r in rounds_E)
        e0_rounds = tuple(r for r in (13, 14, 15) if r in rounds_E)

    for r in w_rounds:
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
        w0 = cnf.vec(); w1 = e13.make_xor_twin(cnf, w0, xw, b13.dW_mod[r])
        for b in range(32):
            if (s0m >> b) & 1: e13.add_lin_s0_bit(cnf, w0, b, (s0v >> b) & 1)
            if (s1m >> b) & 1: e13.add_lin_s1_bit(cnf, w0, b, (s1v >> b) & 1)
        for A, E, W in ((A0, E0, w0), (A1, E1, w1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W]))

    for r in e0_rounds:
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)
    return cnf, A0, A1, E0, E1

def run_job(job):
    wid, tag, kw, seed, tout = job
    cnf, A0, A1, E0, E1 = build_custom(**kw)
    p = f"/tmp/r39_19o_{os.getpid()}_{wid}.cnf"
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
    sol = None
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
        sA0 = {i: g(A0[i]) for i in A0}; sA1 = {i: g(A1[i]) for i in A1}
        sE0 = {i: g(E0[i]) for i in E0}; sE1 = {i: g(E1[i]) for i in E1}
        sol = (tag, sA0, sA1, sE0, sE1)
        extra = f" | A0[18..21]={' '.join(f'{sA0[i]:08x}' for i in range(18,22))}"
        if kw.get("full_8_17"):
            ok, why = b13.verify_spine(sA0, sA1, sE0, sE1)
            extra += f" VERIFY={why}"
    return f"  [w{wid:2d}] {tag:48s}: {st:6s} in {dt:6.2f}s (cl={len(cnf.cl)}){extra}", sol

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    recs = c13.load_v3_top(os.path.join(dirp, "v3_top_tails.txt"))
    l_recs = c13.load_v3_top(os.path.join(dirp, "v3_19l_de14zero.txt"))

    l15 = (l_recs[14][1], l_recs[14][2], l_recs[14][3], l_recs[14][4]) # +4.72b hw17=7 hw14=3
    l6  = (l_recs[5][1],  l_recs[5][2],  l_recs[5][3],  l_recs[5][4])  # +4.77b hw17=6 hw14=4 dE17=807c1c01!
    l4  = (l_recs[3][1],  l_recs[3][2],  l_recs[3][3],  l_recs[3][4])  # +4.42b hw17=6 hw14=4 dE17=807c2401!
    t3  = (recs[2][1], recs[2][2], recs[2][3], recs[2][4])             # +4.84b hw17=6

    # Exact SAT A[18..21] found for 19l#15 in 19n[w11]!
    A15_0 = [0x11c4765c, 0x1832e704, 0xde956375, 0x32a0bf1d]
    A15_1 = [(A15_0[j] + ((l15[1][j] - l15[0][j]) & M)) & M for j in range(4)]

    TOUT = 35
    jobs = [
        # Push 19l#15 with its EXACT r17+links SAT A[18..21]!
        (0,  "19l#15 fixA_SAT -> r16,17 + links17..21",        dict(v3_tuple=l15, fix_A=(A15_0, A15_1), rounds_E=(16,17)), 101, TOUT),
        (1,  "19l#15 fixA_SAT -> FULL r13..17 (V2 E13..16!)", dict(v3_tuple=l15, fix_A=(A15_0, A15_1), rounds_E=(13,14,15,16,17)), 102, TOUT),
        (2,  "19l#15 fixA_SAT -> FULL r13..17 (E16 FREE!)",   dict(v3_tuple=l15, fix_A=(A15_0, A15_1), rounds_E=(13,14,15,16,17), free_e16=True), 103, TOUT),
        (3,  "19l#15 fixA_SAT -> FULL r8..17 (10 ROUNDS!!)",  dict(v3_tuple=l15, fix_A=(A15_0, A15_1), full_8_17=True), 104, TOUT),
        # Also test 19l#15 freeA on r16,17 AND FULL r13..17!
        (4,  "19l#15 freeA    -> r16,17 + links17..21",       dict(v3_tuple=l15, fix_A=None, rounds_E=(16,17)), 105, TOUT),
        (5,  "19l#15 freeA    -> FULL r13..17 (V2 E13..16!)", dict(v3_tuple=l15, fix_A=None, rounds_E=(13,14,15,16,17)), 106, TOUT),
        # Test hw17=6 0x807... tails on r17+links (tout=35s)!
        (6,  "19l#06 (hw17=6 +4.77b) freeA -> r17+links",     dict(v3_tuple=l6,  fix_A=None, rounds_E=(17,)), 107, TOUT),
        (7,  "19l#04 (hw17=6 +4.42b) freeA -> r17+links",     dict(v3_tuple=l4,  fix_A=None, rounds_E=(17,)), 108, TOUT),
    ]
    print(f"[19o] Launching 8 breakthrough push jobs on 19l#15 & hw17=6 0x807... tails (4 threads, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    sols = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg, sol in ex.map(run_job, jobs):
            print(msg, flush=True)
            if sol is not None: sols.append(sol)
    print(f"\n[19o] Done in {time.time()-t0:.2f}s | SAT hits = {len(sols)}/{len(jobs)}")
    for tag, sA0, sA1, sE0, sE1 in sols:
        print("  SOL:", tag)
        ks = sorted(sA0.keys()); ke = sorted(sE0.keys())
        print(f"    A0[{ks[0]}..{ks[-1]}]:", " ".join(f"{sA0[i]:08x}" for i in ks))
        print(f"    A1[{ks[0]}..{ks[-1]}]:", " ".join(f"{sA1[i]:08x}" for i in ks))
        print(f"    E0[{ke[0]}..{ke[-1]}]:", " ".join(f"{sE0[i]:08x}" for i in ke))
        print(f"    E1[{ke[0]}..{ke[-1]}]:", " ".join(f"{sE1[i]:08x}" for i in ke))

if __name__ == "__main__":
    main()
