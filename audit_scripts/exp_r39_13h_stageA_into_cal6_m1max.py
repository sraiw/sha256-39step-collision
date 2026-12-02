#!/usr/bin/env python3
"""
exp_r39_13h_stageA_into_cal6_m1max.py — Exact 2-Phase Stage-A -> [cal6] V3 Spine Solver!
Phase 1 (~10s): Harvest 9 distinct Stage-A A[18..21] solutions (dA[14]=0, dA[15]=0, dA[16]=dA_V2[16]=0x04c00000)
                for top hw(xE17)=6 V3 tails (#1 +5.16b, #2 +4.92b, #3 +4.84b)!
Phase 2 (~60s): Plug each Stage-A A[18..21] constant (+ w0=V2 control!) into the EXACT [cal6] r=8..17
                SAT connector (A[18..21] FIXED, E0[11..21] ALL FREE, d[17] & dE[18] FREE, default CaDiCaL!)
                that solved V2 in 17.39s on 1 core!
"""
import sys, os, time, subprocess, argparse
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13d_stageA_fast_bridge as d13

M = b13.M

def get_de19(hdr):
    for tok in hdr.split():
        if tok.startswith("dE19="): return int(tok[5:], 16)
    return 0xfff80020

def harvest_stageA(job):
    idx, tag, de19, a0, a1, e0, e1, seed, cadical = job
    cnf, A0, A1, E0, E1 = d13.build_stageA_now17(a0, a1, e0, e1, pin_da13=False, pin_da16_v2=True)
    p = f"/tmp/r39_13hA_{idx}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run([cadical, "-q", f"--seed={seed}", "-t", "20", p], capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    if res.returncode != 10:
        return f"  [A{idx}] {tag:28s}: {res.returncode} in {dt:.2f}s", None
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
    fA0 = [g(A0[i]) for i in range(18, 22)]
    fA1 = [g(A1[i]) for i in range(18, 22)]
    return f"  [A{idx}] {tag:28s}: SAT in {dt:4.2f}s | A0[18..21]={' '.join(f'{x:08x}' for x in fA0)}", (tag, de19, fA0, fA1, e0, e1)

def build_cal6_for_v3(fix_A0, fix_A1, v3_E0, v3_E1, free_16=False):
    """EXACT [cal6] encoding: fix A[18..21] to Stage-A constants, E0[11..21] ALL FREE, d[17] & dE[18] FREE!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        if i >= 18:
            A0[i] = cnf.const32(fix_A0[i - 18]); A1[i] = cnf.const32(fix_A1[i - 18])
        else:
            A0[i] = cnf.vec()
            if i == 17 or (free_16 and i == 16): A1[i] = cnf.vec()
            else: A1[i] = A0[i] if b13.dA_v2[i] == 0 else cnf.add2(A0[i], cnf.const32(b13.dA_v2[i]))
    for i in range(11, 22):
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
        elif i in (17, 18) or (free_16 and i == 16):
            E1[i] = cnf.vec()
        else:
            E1[i] = E0[i] if b13.dE_v2[i] == 0 else cnf.add2(E0[i], cnf.const32(b13.dE_v2[i]))
    cnf.eq_bit(E0[12][30], cnf.ZERO)

    # Exact r=18 dE18==0
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))

    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(b13.dW_mod[9])]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(b13.dW_mod[10])]))
    W0, W1 = {}, {}
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(b13.dW_mod[r]))
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))
    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)
    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(b13.ds0_11)))
    cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(b13.ds0_12)))
    cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(b13.ds0_16)))
    cnf.eq32(cnf.s1(W1[16]), cnf.add2(cnf.s1(W0[16]), cnf.const32(b13.ds1_16)))
    cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(b13.ds0_17)))
    cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(b13.ds1_17)))
    return cnf, A0, A1, E0, E1

def run_cal6(job):
    wid, tag, de19, fa0, fa1, e0, e1, free_16, seed, cadical, tout = job
    cnf, A0, A1, E0, E1 = build_cal6_for_v3(fa0, fa1, e0, e1, free_16=free_16)
    p = f"/tmp/r39_13hB_{wid}.cnf"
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
        return f"  [B{wid}] {tag:34s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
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
    sA0 = {i: g(A0[i]) for i in range(7, 22)}; sA1 = {i: g(A1[i]) for i in range(7, 22)}
    sE0 = {i: g(E0[i]) for i in range(11, 22)}; sE1 = {i: g(E1[i]) for i in range(11, 22)}
    ok, why = b13.verify_spine(sA0, sA1, sE0, sE1)
    hw17 = bin(sE0[21]^sE1[21]).count("1"); diff = bin((sA0[8]^sA0[7])^(~sE0[12]&M)).count("1")
    return f"  [B{wid}] {tag:34s}: SAT!!! ({why}) in {dt:5.2f}s | hw17={hw17} diff={diff} dE17={(sE1[21]-sE0[21])&M:08x}", (tag, de19, sA0, sA1, sE0, sE1) if ok else None

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--tails", required=True)
    ap.add_argument("--tout", type=int, default=65)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    recs = c13.load_v3_top(args.tails)

    print("=== PHASE 1: Harvesting 9 Stage-A A[18..21] solutions (dA14=dA15=0, dA16=V2) ===", flush=True)
    a_jobs = [
        (0, "V3 #1 (+5.16b) s1", get_de19(recs[0][0]), recs[0][1], recs[0][2], recs[0][3], recs[0][4], 101, args.cadical),
        (1, "V3 #1 (+5.16b) s2", get_de19(recs[0][0]), recs[0][1], recs[0][2], recs[0][3], recs[0][4], 202, args.cadical),
        (2, "V3 #1 (+5.16b) s3", get_de19(recs[0][0]), recs[0][1], recs[0][2], recs[0][3], recs[0][4], 303, args.cadical),
        (3, "V3 #2 (+4.92b) s1", get_de19(recs[1][0]), recs[1][1], recs[1][2], recs[1][3], recs[1][4], 404, args.cadical),
        (4, "V3 #2 (+4.92b) s2", get_de19(recs[1][0]), recs[1][1], recs[1][2], recs[1][3], recs[1][4], 505, args.cadical),
        (5, "V3 #3 (+4.84b) s1", get_de19(recs[2][0]), recs[2][1], recs[2][2], recs[2][3], recs[2][4], 606, args.cadical),
        (6, "V3 #4 (+4.84b) s1", get_de19(recs[3][0]), recs[3][1], recs[3][2], recs[3][3], recs[3][4], 707, args.cadical),
        (7, "V3 #5 (+4.82b) s1", get_de19(recs[4][0]), recs[4][1], recs[4][2], recs[4][3], recs[4][4], 808, args.cadical),
        (8, "V3 #7 (+4.80b) s1", get_de19(recs[6][0]), recs[6][1], recs[6][2], recs[6][3], recs[6][4], 909, args.cadical),
    ]
    stageA_hits = []
    with ThreadPoolExecutor(max_workers=9) as ex:
        for msg, rec in ex.map(harvest_stageA, a_jobs):
            print(msg, flush=True)
            if rec is not None: stageA_hits.append(rec)

    print(f"\n=== PHASE 2: Running [cal6] r=8..17 connector on V2 control + {len(stageA_hits)} V3 Stage-A states ===", flush=True)
    v2_a0 = [b13.Av0[i] for i in range(18, 22)]; v2_a1 = [b13.Av1[i] for i in range(18, 22)]
    v2_e0 = [b13.Ev0[i] for i in range(18, 22)]; v2_e1 = [b13.Ev1[i] for i in range(18, 22)]
    b_jobs = [(0, "CAL V2 [cal6] control", 0xfff80020, v2_a0, v2_a1, v2_e0, v2_e1, False, 111, args.cadical, args.tout)]
    for k, (tag, de19, fa0, fa1, e0, e1) in enumerate(stageA_hits[:9]):
        b_jobs.append((k + 1, tag, de19, fa0, fa1, e0, e1, (k >= 6), 222 + k*37, args.cadical, args.tout))

    solved = []
    with ThreadPoolExecutor(max_workers=10) as ex:
        for msg, rec in ex.map(run_cal6, b_jobs):
            print(msg, flush=True)
            if rec is not None: solved.append(rec)
    with open(args.out, "w") as f:
        for tag, de19, sA0, sA1, sE0, sE1 in solved:
            f.write(f"# {tag} dE19={de19:08x}\n")
            f.write("A0 " + " ".join(f"{sA0.get(i,0):08x}" for i in range(7, 26)) + "\n")
            f.write("A1 " + " ".join(f"{sA1.get(i,0):08x}" for i in range(7, 26)) + "\n")
            f.write("E0 " + " ".join(f"{sE0.get(i,0):08x}" for i in range(11, 26)) + "\n")
            f.write("E1 " + " ".join(f"{sE1.get(i,0):08x}" for i in range(11, 26)) + "\n")
    print(f"\nSolved {len(solved)}/{len(b_jobs)} FULL [cal6] V3 spines -> {args.out}")

if __name__ == "__main__":
    main()
