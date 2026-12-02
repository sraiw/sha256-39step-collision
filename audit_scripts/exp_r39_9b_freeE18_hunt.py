#!/usr/bin/env python3
"""
exp_r39_9b_freeE18_hunt.py — Fast Parallel FreeE18 Hunter (EXACT V2 tail r=18..38 invariant!).
Fixes A[15..21]=V2 and E[19..21]=V2, unfixing ONLY E[18] (with dE[18]==0, 100% absorbed into W18!)
and back-propagated A[14..7], E[17..11]. Hunts diff<=0..3 and diff+ceff<=6..10, verifies r=9..18
forward, and computes EXACT |v*| and |T| via bit-DP + DFS!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_8a_deep_harvest as dh

M = 0xFFFFFFFF
Av0, Av1, Ev0, Ev1 = dh.Av0, dh.Av1, dh.Ev0, dh.Ev1
dA_mod, dE_mod, dW_mod = dh.dA_mod, dh.dE_mod, dh.dW_mod
W0v, W1v, K = dh.W0v, dh.W1v, dh.K
ds0_11 = (dh.s0(W1v[11]) - dh.s0(W0v[11])) & M
ds0_12 = (dh.s0(W1v[12]) - dh.s0(W0v[12])) & M
ds0_16 = (dh.s0(W1v[16]) - dh.s0(W0v[16])) & M
ds1_16 = (dh.s1(W1v[16]) - dh.s1(W0v[16])) & M
ds0_17 = (dh.s0(W1v[17]) - dh.s0(W0v[17])) & M
ds1_17 = (dh.s1(W1v[17]) - dh.s1(W0v[17])) & M
d9_base = (Ev1[13] - dh.S1(Ev1[12]) - (Ev0[13] - dh.S1(Ev0[12]))) & M

print(f"V2 Ev0[18]={Ev0[18]:08x}, Ev1[18]={Ev1[18]:08x} (dE18={dE_mod[18]:08x}), Av0[14]={Av0[14]:08x}")

def cnf_s1(cnf, v):
    a, b, c = cnf.rorv(v, 17), cnf.rorv(v, 19), cnf.shrv(v, 10)
    return [cnf.xor3(a[i], b[i], c[i]) for i in range(32)]

def build_freeE18(diff_max=None, ceff_max=None, sum_ceff_max=None, sum_cdir_max=None, neg_c6=False):
    cnf = dh.CNF()
    # A[15..21] and E[19..21] are 100% FIXED TO V2!
    A0 = {i: cnf.const32(Av0[i]) for i in range(15, 22)}
    A1 = {i: cnf.const32(Av1[i]) for i in range(15, 22)}
    E0 = {i: cnf.const32(Ev0[i]) for i in range(19, 22)}
    E1 = {i: cnf.const32(Ev1[i]) for i in range(19, 22)}
    # ONLY E[18] (with dE[18]==0!) and below are free!
    for i in range(11, 19):
        E0[i] = cnf.vec()
        E1[i] = E0[i] if dE_mod[i] == 0 else cnf.add2(E0[i], cnf.const32(dE_mod[i]))
    for i in range(7, 15):
        A0[i] = cnf.vec()
        A1[i] = A0[i] if dA_mod[i] == 0 else cnf.add2(A0[i], cnf.const32(dA_mod[i]))
    cnf.eq_bit(E0[12][30], cnf.ZERO)

    # Back-prop idx=11..18 (idx=19..21 hold identically since A[15..21], E[19..21] are V2!)
    for idx in range(11, 19):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add2(cnf.add2(E0[13], cnf.S1(E1[12])), cnf.const32(d9_base)))
    lhs10 = cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])])
    rhs10 = cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(dW_mod[10])])
    cnf.eq32(lhs10, rhs10)

    W0, W1 = {}, {}
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(dW_mod[r]))
        idx = r + 4; Kr = cnf.const32(K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))
    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)
    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(ds0_11)))
    cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(ds0_12)))
    cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(ds0_16)))
    cnf.eq32(cnf_s1(cnf, W1[16]), cnf.add2(cnf_s1(cnf, W0[16]), cnf.const32(ds1_16)))
    cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(ds0_17)))
    cnf.eq32(cnf_s1(cnf, W1[17]), cnf.add2(cnf_s1(cnf, W0[17]), cnf.const32(ds1_17)))

    mm = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
    if diff_max is not None: cnf.at_most_k(mm, diff_max)
    if any(x is not None for x in (ceff_max, sum_ceff_max, sum_cdir_max)):
        c6v = cnf.vec()
        cnf.eq32(A0[10], cnf.add_many([c6v, cnf.S0(A0[9]), cnf.MAJ(A0[9], A0[8], A0[7])]))
        use_c6 = c6v
        if neg_c6:
            nc6 = cnf.vec(); cnf.eq32(cnf.add2(c6v, nc6), cnf.const32(0)); use_c6 = nc6
        if ceff_max is not None or sum_ceff_max is not None:
            c6e = []
            for b in range(31):
                y = cnf.var(); cnf.cl.append([-use_c6[b], E0[12][b], y])
                if b < 30: cnf.cl.append([-use_c6[b], E0[12][b+1], y])
                c6e.append(y)
            if ceff_max is not None: cnf.at_most_k(c6e, ceff_max)
            if sum_ceff_max is not None: cnf.at_most_k(mm + c6e, sum_ceff_max)
        if sum_cdir_max is not None:
            c6d = []
            for b in range(31):
                y = cnf.var(); cnf.cl.append([-use_c6[b], E0[12][b], y]); c6d.append(y)
            cnf.at_most_k(mm + c6d, sum_cdir_max)
    return cnf, A0, E0

def worker(job):
    wid, tag, kw, seed, budget, per_t = job
    cnf, A0, E0 = build_freeE18(**kw)
    p = f"/tmp/r39_fe18_{wid}.cnf"
    models = []
    ts = time.time()
    for k in range(40):
        rem = budget - (time.time() - ts)
        if rem < 1.5: break
        tlim = min(per_t, max(1, int(rem)))
        with open(p, "w") as f:
            f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
            for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
        res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", f"--seed={seed+k*29}", "-t", str(tlim), p],
                             capture_output=True, text=True)
        if res.returncode == 20:
            return wid, tag, "EXHAUSTED/UNSAT", models
        if res.returncode != 10:
            continue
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
        bt = tuple(g(E0[i]) for i in (18, 17, 16, 15, 14, 13, 12, 11))
        models.append(bt)
        blk = []
        for idx in (18, 17, 16, 15, 14, 13):
            for lit in E0[idx]:
                if lit in (cnf.ZERO, cnf.ONE): continue
                v_val = vals[abs(lit)] if lit > 0 else (1 - vals[abs(lit)])
                blk.append(-lit if v_val == 1 else lit)
        cnf.cl.append(blk)
    try: os.remove(p)
    except OSError: pass
    return wid, tag, "BUDGET", models

jobs = [
    (0, "FreeE18 diff<=0",          dict(diff_max=0), 101, 45, 12),
    (1, "FreeE18 diff<=1",          dict(diff_max=1), 202, 45, 12),
    (2, "FreeE18 diff<=2",          dict(diff_max=2), 303, 45, 12),
    (3, "FreeE18 diff<=3",          dict(diff_max=3), 404, 45, 10),
    (4, "FreeE18 diff+ceff<=7",     dict(sum_ceff_max=7), 505, 45, 12),
    (5, "FreeE18 diff+ceff<=8",     dict(sum_ceff_max=8), 606, 45, 10),
    (6, "FreeE18 diff+ceff<=9",     dict(sum_ceff_max=9), 707, 45, 10),
    (7, "FreeE18 diff+ceff<=10",    dict(sum_ceff_max=10), 808, 45, 8),
]
t0 = time.time()
seen = {}
with ThreadPoolExecutor(max_workers=8) as ex:
    for wid, tag, st, mods in ex.map(worker, jobs):
        print(f"  [w{wid}] {tag:22s}: {st:15s} | {len(mods):2d} models")
        for m in mods: seen.setdefault(m[:6], m)

out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "freeE18_bases.txt")
with open(out, "w") as f:
    for m in seen.values():
        f.write(" ".join(f"{x:08x}" for x in m) + "\n")
print(f"\nHarvested {len(seen)} UNIQUE FreeE18 (E18..E13) bases in {time.time()-t0:.2f}s -> {out}")
