#!/usr/bin/env python3
"""
exp_r39_12c_freeALL_diffonly_m1max.py — 10-Core Progressive Free-Value V2-Trail Hunt (NO ceff slowdown!)
Removes c6/ceff clauses from SAT (which slowed 12b down 30x) and progressively unlocks:
  - Tier 1 (w0..w2): A[18..21]=V2 FIXED, E[11..21] & A[7..17] FREE (only 1 extra word E[21] unlocked!)
  - Tier 2 (w3..w5): A[20..21]=V2 FIXED, E[11..21] & A[7..19] FREE (+60 extra free bits!)
  - Tier 3 (w6..w9): ALL A[7..21] & E[11..21] FREE (+235 extra free bits!)
Hunts diff <= 4, 2, 1, 0! Any SAT base immediately plugs into our exact F11/F12 C sweeper & 8-seed SMC!
"""
import sys, os, time, subprocess, argparse, math
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_12b_freeALL_v2_m1max as b12

def build_tiered(pin_a_from=22, diff_max=None):
    cnf = b12.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        if i >= pin_a_from:
            A0[i] = cnf.const32(b12.Av0[i]); A1[i] = cnf.const32(b12.Av1[i])
        else:
            A0[i] = cnf.vec()
            A1[i] = A0[i] if b12.dA_v2[i] == 0 else cnf.add2(A0[i], cnf.const32(b12.dA_v2[i]))
    for i in range(11, 22):
        E0[i] = cnf.vec()
        E1[i] = E0[i] if b12.dE_v2[i] == 0 else cnf.add2(E0[i], cnf.const32(b12.dE_v2[i]))
    cnf.eq_bit(E0[12][30], cnf.ZERO)

    # Lock exact V2 XOR-carry bits on any unpinned step-17 state words
    for i in (18, 19, 20):
        if i >= pin_a_from: continue
        for b in range(32):
            if (b12.xA_v2[i] >> b) & 1:
                cnf.eq_bit(A0[i][b], cnf.ONE if ((b12.Av0[i] >> b) & 1) else cnf.ZERO)
            else:
                cnf.eq_bit(A0[i][b], A1[i][b])
    for i in (19, 20, 21):
        for b in range(32):
            if (b12.xE_v2[i] >> b) & 1:
                cnf.eq_bit(E0[i][b], cnf.ONE if ((b12.Ev0[i] >> b) & 1) else cnf.ZERO)
            else:
                cnf.eq_bit(E0[i][b], E1[i][b])

    # Exact r=18 differential equations (dE18=0, dA18=-2^30)
    cnf.eq32(cnf.add2(cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])),
             cnf.add_many([cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19]), cnf.const32(b12.dT1_18_req)]))
    if pin_a_from > 19:
        cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]),
                 cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(b12.dMAJ_18_req)))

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

    if diff_max is not None:
        mm = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
        cnf.at_most_k(mm, diff_max)
    return cnf, A0, A1, E0, E1

def run_job(job):
    wid, tag, kw, seed, cadical, tout = job
    cnf, A0, A1, E0, E1 = build_tiered(**kw)
    p = f"/tmp/r39_12c_{wid}.cnf"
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
        return f"  [w{wid}] {tag:34s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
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
    c6 = (sA0[10] - b12.S0(sA0[9]) - b12.MJ(sA0[9], sA0[8], sA0[7])) & b12.M
    diff = bin((sA0[8]^sA0[7])^(~sE0[12]&b12.M)).count("1")
    vt, vcnt = b12.exact_v_max(sA0[8], sA0[7], sE0[12], sE0[11], c6)
    estT = vcnt * (10125.0 / 65536.0)
    msg = (f"  [w{wid}] {tag:34s}: SAT!!! in {dt:5.2f}s | diff={diff:2d} c6={c6:08x} | "
           f"|v*|={vcnt:,} (2^{math.log2(vcnt):.2f}) est|T|~{int(estT):,} (2^{math.log2(estT):.2f}!!)")
    return msg, (tag, 0xfff80020, sA0, sA1, sE0, sE1)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--tout", type=int, default=45)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    jobs = [
        (0, "T1 FreeE18..21 (A18..21=V2) d<=2", dict(pin_a_from=18, diff_max=2), 101, args.cadical, args.tout),
        (1, "T1 FreeE18..21 (A18..21=V2) d<=1", dict(pin_a_from=18, diff_max=1), 202, args.cadical, args.tout),
        (2, "T1 FreeE18..21 (A18..21=V2) d<=0", dict(pin_a_from=18, diff_max=0), 303, args.cadical, args.tout),
        (3, "T2 FreeA18..19+E18..21 d<=2",      dict(pin_a_from=20, diff_max=2), 404, args.cadical, args.tout),
        (4, "T2 FreeA18..19+E18..21 d<=1",      dict(pin_a_from=20, diff_max=1), 505, args.cadical, args.tout),
        (5, "T2 FreeA18..19+E18..21 d<=0",      dict(pin_a_from=20, diff_max=0), 606, args.cadical, args.tout),
        (6, "T3 FreeALL_V2 diff<=4 (CAL)",      dict(pin_a_from=22, diff_max=4), 707, args.cadical, args.tout),
        (7, "T3 FreeALL_V2 diff<=2",            dict(pin_a_from=22, diff_max=2), 808, args.cadical, args.tout),
        (8, "T3 FreeALL_V2 diff<=1",            dict(pin_a_from=22, diff_max=1), 909, args.cadical, args.tout),
        (9, "T3 FreeALL_V2 diff<=0 (GRAIL!)",   dict(pin_a_from=22, diff_max=0), 1010, args.cadical, args.tout),
    ]
    t0 = time.time()
    recs = []
    with ThreadPoolExecutor(max_workers=10) as ex:
        for msg, rec in ex.map(run_job, jobs):
            print(msg, flush=True)
            if rec is not None: recs.append(rec)
    with open(args.out, "w") as f:
        for tag, de19, sA0, sA1, sE0, sE1 in recs:
            f.write(f"# {tag} dE19={de19:08x}\n")
            f.write("A0 " + " ".join(f"{sA0.get(i,0):08x}" for i in range(7, 26)) + "\n")
            f.write("A1 " + " ".join(f"{sA1.get(i,0):08x}" for i in range(7, 26)) + "\n")
            f.write("E0 " + " ".join(f"{sE0.get(i,0):08x}" for i in range(11, 26)) + "\n")
            f.write("E1 " + " ".join(f"{sE1.get(i,0):08x}" for i in range(11, 26)) + "\n")
    print(f"\nSolved {len(recs)}/10 tiered FreeALL_V2 spines in {time.time()-t0:.2f}s -> {args.out}")

if __name__ == "__main__":
    main()
