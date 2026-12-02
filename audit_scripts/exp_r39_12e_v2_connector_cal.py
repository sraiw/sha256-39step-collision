#!/usr/bin/env python3
"""
exp_r39_12e_v2_connector_cal.py — Calibrate the EXACT r=8..17 SAT Connector Sweet Spot!
Tests how fast CaDiCaL reconnects V2's step-17 differential state (A0/E0 VALUES completely FREE,
ONLY step-17 diffs dA[18..21], xA[18..20], dE[18..21], xE[19..21] pinned!) as we progressively
free the middle differential rounds (r=13 alone -> r=12..13 -> r=11..13 -> r=9..13)!
This tells us in 20 seconds the EXACT SAT formulation that solves r=8..17 for V3 tails!
"""
import os, sys, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_12b_freeALL_v2_m1max as b12

def build_connector(free_d_rounds, free_a_step17=True, free_e_step17=True):
    """
    free_d_rounds: set of indices i in {13,14,15,16,17} where dA[i], dE[i] are FREE
    (while all other indices keep V2's modular diffs, and all VALUES A0, E0 are FREE!).
    """
    cnf = b12.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        if i >= 18 and not free_a_step17:
            A0[i] = cnf.const32(b12.Av0[i]); A1[i] = cnf.const32(b12.Av1[i])
        else:
            A0[i] = cnf.vec()
            if i in free_d_rounds and i not in (14, 15): # keep dA10=dA11=0? Test both!
                A1[i] = cnf.vec()
            else:
                A1[i] = A0[i] if b12.dA_v2[i] == 0 else cnf.add2(A0[i], cnf.const32(b12.dA_v2[i]))
    for i in range(11, 22):
        if i >= 18 and not free_e_step17:
            E0[i] = cnf.const32(b12.Ev0[i]); E1[i] = cnf.const32(b12.Ev1[i])
        else:
            E0[i] = cnf.vec()
            if i in free_d_rounds:
                E1[i] = cnf.vec()
            else:
                E1[i] = E0[i] if b12.dE_v2[i] == 0 else cnf.add2(E0[i], cnf.const32(b12.dE_v2[i]))
    cnf.eq_bit(E0[12][30], cnf.ZERO)

    # Pin exact XOR sign bits on step-17 state (only ~21 bits!)
    if free_a_step17:
        for i in (18, 19, 20):
            for b in range(32):
                if (b12.xA_v2[i] >> b) & 1:
                    cnf.eq_bit(A0[i][b], cnf.ONE if ((b12.Av0[i] >> b) & 1) else cnf.ZERO)
                else:
                    cnf.eq_bit(A0[i][b], A1[i][b])
        cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]),
                 cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(b12.dMAJ_18_req)))
    if free_e_step17:
        for i in (19, 20, 21):
            for b in range(32):
                if (b12.xE_v2[i] >> b) & 1:
                    cnf.eq_bit(E0[i][b], cnf.ONE if ((b12.Ev0[i] >> b) & 1) else cnf.ZERO)
                else:
                    cnf.eq_bit(E0[i][b], E1[i][b])
        cnf.eq32(cnf.add2(cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])),
                 cnf.add_many([cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19]), cnf.const32(b12.dT1_18_req)]))

    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(b12.dW_mod[9])]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(b12.dW_mod[10])]))
    W0, W1 = {}, {}
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(b12.dW_mod[r]))
        idx = r + 4; Kr = cnf.const32(b12.K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))
    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)
    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(b12.ds0_11)))
    cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(b12.ds0_12)))
    cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(b12.ds0_16)))
    cnf.eq32(cnf.s1(W1[16]), cnf.add2(cnf.s1(W0[16]), cnf.const32(b12.ds1_16)))
    cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(b12.ds0_17)))
    cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(b12.ds1_17)))
    return cnf

def run_one(job):
    wid, tag, kw = job
    cnf = build_connector(**kw)
    p = f"/tmp/r39_cal12e_{wid}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", "-t", "20", p], capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    st = {10: "SAT", 20: "UNSAT"}.get(res.returncode, f"TO({res.returncode})")
    return f"  [cal{wid}] {tag:40s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})"

if __name__ == "__main__":
    jobs = [
        (0, "all d fixed, ALL vals FREE (no diff!)", dict(free_d_rounds=set(), free_a_step17=True, free_e_step17=True)),
        (1, "free d[17] (r13) only, vals FREE",      dict(free_d_rounds={17}, free_a_step17=True, free_e_step17=True)),
        (2, "free d[16,17] (r12..13), vals FREE",    dict(free_d_rounds={16,17}, free_a_step17=True, free_e_step17=True)),
        (3, "free d[15,16,17] (r11..13), vals FREE", dict(free_d_rounds={15,16,17}, free_a_step17=True, free_e_step17=True)),
        (4, "free d[14..17] (r10..13), vals FREE",   dict(free_d_rounds={14,15,16,17}, free_a_step17=True, free_e_step17=True)),
        (5, "free d[13..17] (r9..13), vals FREE",    dict(free_d_rounds={13,14,15,16,17}, free_a_step17=True, free_e_step17=True)),
        (6, "free d[17] only, A18..21=V2 fixed",     dict(free_d_rounds={17}, free_a_step17=False, free_e_step17=True)),
        (7, "free d[16,17], A18..21=V2 fixed",       dict(free_d_rounds={16,17}, free_a_step17=False, free_e_step17=True)),
    ]
    with ThreadPoolExecutor(max_workers=8) as ex:
        for line in ex.map(run_one, jobs):
            print(line, flush=True)
