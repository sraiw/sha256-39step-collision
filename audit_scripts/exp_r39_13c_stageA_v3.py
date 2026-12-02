#!/usr/bin/env python3
"""
exp_r39_13c_stageA_v3.py — Fast ~6k-clause Stage-A V3 Bridge Solver!
Tests top hw(xE17)=6 V3 tails from v3_top_tails.txt (+4.7..+5.16 bits vs V2!) on ONLY:
  - A[14..21], E[17..21], W[17] (ZERO E[11..16], ZERO W[11..16], ZERO r=19..21!)
  - Exact V3 step-17 sparse diffs (dA[18..21], xA[18..20], dE[19..21], xE[19..21])
  - Exact r=18 differential equations (dE18=0, dA18=-2^30)
  - 4 backward T2 state-links => dA[15]==0, dA[14]==0 (and optionally dA[13]==dA_V2[13] + W17 ds0/ds1!)
"""
import sys, os, time, subprocess, argparse
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13

def load_v3_top(path):
    recs = []
    with open(path) as f:
        hdr = a0 = a1 = e0 = None
        for line in f:
            line = line.strip()
            if line.startswith("#"): hdr = line[2:]
            elif line.startswith("A0 "): a0 = [int(x, 16) for x in line.split()[1:]]
            elif line.startswith("A1 "): a1 = [int(x, 16) for x in line.split()[1:]]
            elif line.startswith("E0 "): e0 = [int(x, 16) for x in line.split()[1:]]
            elif line.startswith("E1 ") and e0 is not None:
                e1 = [int(x, 16) for x in line.split()[1:]]
                recs.append((hdr, a0, a1, e0, e1)); a0 = a1 = e0 = None
    return recs

def build_stageA(v3_A0, v3_A1, v3_E0, v3_E1, pin_da13=True, pin_w17=True):
    cnf = b13.CNF()
    M = b13.M
    A0, A1, E0, E1 = {}, {}, {}, {}
    # idx = 13..21 for A (13 needed if pin_da13), 17..21 for E
    start_a = 13 if pin_da13 else 14
    start_e = 17 if pin_da13 else 18
    for i in range(start_a, 22):
        A0[i] = cnf.vec()
        if i in (14, 15, 21): A1[i] = A0[i] # dA10=0, dA11=0, dA17=0!
        elif i == 13: A1[i] = cnf.add2(A0[i], cnf.const32(b13.dA_v2[13])) # dA9 = V2!
        elif i >= 18:
            j = i - 18
            d = (v3_A1[j] - v3_A0[j]) & M
            A1[i] = A0[i] if d == 0 else cnf.add2(A0[i], cnf.const32(d))
            xv = v3_A0[j] ^ v3_A1[j]
            for b in range(32):
                if (xv >> b) & 1:
                    cnf.eq_bit(A0[i][b], cnf.ONE if ((v3_A0[j] >> b) & 1) else cnf.ZERO)
                else:
                    cnf.eq_bit(A0[i][b], A1[i][b])
        else:
            A1[i] = cnf.vec() # dA[16] (dA12) and dA[17] (dA13) FREE!

    for i in range(start_e, 22):
        E0[i] = cnf.vec()
        if i >= 19:
            j = i - 18
            d = (v3_E1[j] - v3_E0[j]) & M
            E1[i] = E0[i] if d == 0 else cnf.add2(E0[i], cnf.const32(d))
            xv = v3_E0[j] ^ v3_E1[j]
            for b in range(32):
                if (xv >> b) & 1:
                    cnf.eq_bit(E0[i][b], cnf.ONE if ((v3_E0[j] >> b) & 1) else cnf.ZERO)
                else:
                    cnf.eq_bit(E0[i][b], E1[i][b])
        else:
            E1[i] = cnf.vec() # dE[18] (dE14) and dE[17] (dE13) FREE!

    # Exact r=18 differential equations (dE18=0, dA18=-2^30)
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    dMAJ18 = (((v3_A1[0] - v3_A0[0]) & M) + 0xc0000000) & M
    cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]),
             cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ18)))

    # State links idx = start_e .. 21
    for idx in range(start_e, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    if pin_da13 and pin_w17:
        W0_17 = cnf.vec(); W1_17 = cnf.add2(W0_17, cnf.const32(b13.dW_mod[17]))
        K17 = cnf.const32(b13.K[17])
        for A, E, W in ((A0, E0, W0_17), (A1, E1, W1_17)):
            cnf.eq32(E[21], cnf.add_many([A[17], E[17], cnf.S1(E[20]), cnf.CH(E[20], E[19], E[18]), K17, W]))
        cnf.eq32(cnf.s0(W1_17), cnf.add2(cnf.s0(W0_17), cnf.const32(b13.ds0_17)))
        cnf.eq32(cnf.s1(W1_17), cnf.add2(cnf.s1(W0_17), cnf.const32(b13.ds1_17)))

    return cnf, A0, A1, E0, E1

def run_job(job):
    wid, tag, a0, a1, e0, e1, kw, seed, cadical, tout = job
    cnf, A0, A1, E0, E1 = build_stageA(a0, a1, e0, e1, **kw)
    p = f"/tmp/r39_13c_{wid}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run([cadical, "-q", f"--seed={seed}", "-t", str(tout), p], capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    st = {10: "SAT", 20: "UNSAT"}.get(res.returncode, f"TO({res.returncode})")
    if res.returncode != 10:
        return f"  [w{wid}] {tag:40s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})"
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
    hwA16 = bin(sA0[16]^sA1[16]).count("1"); hwA17 = bin(sA0[17]^sA1[17]).count("1")
    hwE18 = bin(sE0[18]^sE1[18]).count("1")
    return (f"  [w{wid}] {tag:40s}: SAT!!! in {dt:5.2f}s (v={cnf.nv}) | "
            f"hwA12={hwA16:2d} hwA13={hwA17:2d} hwE14={hwE18:2d} dA12={(sA1[16]-sA0[16])&b13.M:08x}")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--tails", required=True)
    ap.add_argument("--tout", type=int, default=20)
    args = ap.parse_args()
    recs = load_v3_top(args.tails)
    v2_a0 = [b13.Av0[i] for i in range(18, 22)]; v2_a1 = [b13.Av1[i] for i in range(18, 22)]
    v2_e0 = [b13.Ev0[i] for i in range(18, 22)]; v2_e1 = [b13.Ev1[i] for i in range(18, 22)]
    jobs = [
        (0, "CAL V2 StageA (dA13+W17)",      v2_a0, v2_a1, v2_e0, v2_e1, dict(pin_da13=True,  pin_w17=True),  101, args.cadical, args.tout),
        (1, "V3 #1 (+5.16b) StageA dA13+W17", recs[0][1], recs[0][2], recs[0][3], recs[0][4], dict(pin_da13=True,  pin_w17=True),  202, args.cadical, args.tout),
        (2, "V3 #2 (+4.92b) StageA dA13+W17", recs[1][1], recs[1][2], recs[1][3], recs[1][4], dict(pin_da13=True,  pin_w17=True),  303, args.cadical, args.tout),
        (3, "V3 #3 (+4.84b) StageA dA13+W17", recs[2][1], recs[2][2], recs[2][3], recs[2][4], dict(pin_da13=True,  pin_w17=True),  404, args.cadical, args.tout),
        (4, "V3 #4 (+4.84b) StageA dA13+W17", recs[3][1], recs[3][2], recs[3][3], recs[3][4], dict(pin_da13=True,  pin_w17=True),  505, args.cadical, args.tout),
        (5, "V3 #5 (+4.82b) StageA dA13+W17", recs[4][1], recs[4][2], recs[4][3], recs[4][4], dict(pin_da13=True,  pin_w17=True),  606, args.cadical, args.tout),
        (6, "V3 #1 (+5.16b) StageA dA14,15=0", recs[0][1], recs[0][2], recs[0][3], recs[0][4], dict(pin_da13=False, pin_w17=False), 707, args.cadical, args.tout),
        (7, "V3 #2 (+4.92b) StageA dA14,15=0", recs[1][1], recs[1][2], recs[1][3], recs[1][4], dict(pin_da13=False, pin_w17=False), 808, args.cadical, args.tout),
        (8, "V3 #3 (+4.84b) StageA dA14,15=0", recs[2][1], recs[2][2], recs[2][3], recs[2][4], dict(pin_da13=False, pin_w17=False), 909, args.cadical, args.tout),
        (9, "V3 #7 (+4.80b) StageA dA14,15=0", recs[6][1], recs[6][2], recs[6][3], recs[6][4], dict(pin_da13=False, pin_w17=False), 1010, args.cadical, args.tout),
    ]
    with ThreadPoolExecutor(max_workers=10) as ex:
        for msg in ex.map(run_job, jobs):
            print(msg, flush=True)

if __name__ == "__main__":
    main()
