#!/usr/bin/env python3
"""
exp_r39_19i_core_and_frontiers.py — Find Exact Minimal UNSAT Core AND Test New 19g Frontiers!
1. Tests whether `links 17..21 + r=17 + r=18` ALONE (only ~18k clauses!) is already UNSAT on V2->V3#1 / S1-hw7!
2. Tests ALL 12 sparsest brand-new 19g r=8..12 frontiers against V3#1 and S1-hw7 on BOTH:
   - Fast A-side+r17 core (`links 17..21 + r=17 + r=18`)
   - Full 5-round Right Half (`r=13..17`)!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_14a_v3_allout_m1max as a14

M = b13.M

def build_custom_rh(fr, v3_tuple, rounds_E=(13,14,15,16,17), pin_x=True):
    """
    fr = (dE13, dA13, dE14, dE15, dE16, dA16, xE13, xA13, xE14, xE15, xE16, xA16) with dA14=dA15=0!
    """
    dE13, dA13, dE14, dE15, dE16, dA16, xE13, xA13, xE14, xE15, xE16, xA16 = fr
    v3_A0, v3_A1, v3_E0, v3_E1 = v3_tuple
    dA_map = {13: (dA13, xA13), 14: (0, 0), 15: (0, 0), 16: (dA16, xA16)}
    dE_map = {13: (dE13, xE13), 14: (dE14, xE14), 15: (dE15, xE15), 16: (dE16, xE16)}

    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(13, 22):
        A0[i] = cnf.vec()
        if i == 21: A1[i] = A0[i]
        elif i >= 18:
            j = i - 18; d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            A1[i] = A0[i] if d == 0 else e13.make_xor_twin(cnf, A0[i], x, d)
        elif i in dA_map:
            d, x = dA_map[i]
            if d == 0: A1[i] = A0[i]
            elif pin_x: A1[i] = e13.make_xor_twin(cnf, A0[i], x, d)
            else: A1[i] = cnf.add2(A0[i], cnf.const32(d))
        else:
            A1[i] = cnf.vec()

    for i in range(13, 22):
        E0[i] = cnf.vec()
        if i >= 19:
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        elif i in dE_map:
            d, x = dE_map[i]
            if d == 0: E1[i] = E0[i]
            elif pin_x: E1[i] = e13.make_xor_twin(cnf, E0[i], x, d)
            else: E1[i] = cnf.add2(E0[i], cnf.const32(d))
        else:
            E1[i] = cnf.vec()

    # Exact r=18 eqs
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    dMAJ18 = (((v3_A1[0] - v3_A0[0]) & M) + 0xc0000000) & M
    cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]), cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ18)))

    # State links idx = 17..21
    for idx in range(17, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    for r in (13, 14, 15):
        if r not in rounds_E: continue
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    for r in (16, 17):
        if r not in rounds_E: continue
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
        w0 = cnf.vec(); w1 = e13.make_xor_twin(cnf, w0, xw, b13.dW_mod[r])
        for b in range(32):
            if (s0m >> b) & 1: e13.add_lin_s0_bit(cnf, w0, b, (s0v >> b) & 1)
            if (s1m >> b) & 1: e13.add_lin_s1_bit(cnf, w0, b, (s1v >> b) & 1)
        for A, E, W in ((A0, E0, w0), (A1, E1, w1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W]))

    return cnf, A0, A1, E0, E1

def run_job(job):
    wid, tag, fr, v3, rounds_E, pin_x, seed, tout = job
    cnf, A0, A1, E0, E1 = build_custom_rh(fr, v3, rounds_E, pin_x)
    p = f"/tmp/r39_19i_{os.getpid()}_{wid}.cnf"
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
    return f"  [w{wid:2d}] {tag:48s}: {st:6s} in {dt:6.2f}s (cl={len(cnf.cl)})"

def main():
    v2_fr = (
        b13.dE_v2[13], b13.dA_v2[13], b13.dE_v2[14], b13.dE_v2[15], b13.dE_v2[16], b13.dA_v2[16],
        b13.Ev0[13]^b13.Ev1[13], b13.Av0[13]^b13.Av1[13], b13.Ev0[14]^b13.Ev1[14],
        b13.Ev0[15]^b13.Ev1[15], b13.Ev0[16]^b13.Ev1[16], b13.Av0[16]^b13.Av1[16]
    )
    tails_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "v3_top_tails.txt")
    recs = c13.load_v3_top(tails_path)
    s1 = a14.make_shortcut1_tuple()
    r1 = (recs[0][1], recs[0][2], recs[0][3], recs[0][4])

    fr_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "v3_19g_frontiers.txt")
    frs = []
    with open(fr_path) as f:
        for line in f:
            toks = [int(x, 16) for x in line.split()]
            if len(toks) == 12: frs.append(tuple(toks))

    TOUT = 12
    jobs = [
        # Minimal core check on V2:
        (0,  "V2->V3#1 ONLY r17+links17..21 (NO r13..16!)", v2_fr, r1, (17,),          True, 101, TOUT),
        (1,  "V2->V3#1 ONLY r16,17+links17..21",           v2_fr, r1, (16,17),        True, 102, TOUT),
        (2,  "V2->S1   ONLY r17+links17..21 (NO r13..16!)", v2_fr, s1, (17,),          True, 103, TOUT),
        (3,  "V2->S1   ONLY r16,17+links17..21",           v2_fr, s1, (16,17),        True, 104, TOUT),
        # Test top 4 brand-new 19g frontiers on ONLY r17+links AND full r13..17!
        (4,  "19g#1 -> V3#1 ONLY r17+links17..21",         frs[0], r1, (17,),         True, 105, TOUT),
        (5,  "19g#1 -> V3#1 FULL r13..17",                 frs[0], r1, (13,14,15,16,17), True, 106, TOUT),
        (6,  "19g#2 -> V3#1 ONLY r17+links17..21",         frs[1], r1, (17,),         True, 107, TOUT),
        (7,  "19g#2 -> V3#1 FULL r13..17",                 frs[1], r1, (13,14,15,16,17), True, 108, TOUT),
        (8,  "19g#3 -> V3#1 ONLY r17+links17..21",         frs[2], r1, (17,),         True, 109, TOUT),
        (9,  "19g#3 -> V3#1 FULL r13..17",                 frs[2], r1, (13,14,15,16,17), True, 110, TOUT),
        (10, "19g#1 -> S1   ONLY r17+links17..21",         frs[0], s1, (17,),         True, 111, TOUT),
        (11, "19g#3 -> S1   ONLY r17+links17..21",         frs[2], s1, (17,),         True, 112, TOUT),
    ]
    print(f"[19i] Running 12 minimal-core & new-frontier probes (4 threads, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg in ex.map(run_job, jobs):
            print(msg, flush=True)
    print(f"\n[19i] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
