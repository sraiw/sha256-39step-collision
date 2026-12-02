#!/usr/bin/env python3
"""
exp_r39_13f_freeE20_linW_m3.py — Fast Linearized-W FreeE18..20 Harvester (Local 8-Core M3)!
Preserves 100% EXACT V2 r=18..38 tail (p_tail = 2^-74.3138) while freeing E[18], E[19], E[20]
(+95 extra free bits over FixedV2!), using our linearized W11/W12/W16/W17 reduction (zero s0/s1 adders!)
and NO ceff slowdown to harvest diff <= 3 and diff <= 4 bases for exhaustive F12/F11 sweeping!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13e_v3_linearW_connect_m1max as e13

M = b13.M
dch18_v2 = (b13.CH(b13.Ev1[21], b13.Ev1[20], b13.Ev1[19]) - b13.CH(b13.Ev0[21], b13.Ev0[20], b13.Ev0[19])) & M
x20_v2 = b13.Ev0[20] ^ b13.Ev1[20]

def build_freeE20_linW(diff_max, force_new_e19_20=False):
    cnf = b13.CNF()
    A0 = {i: cnf.const32(b13.Av0[i]) for i in range(17, 22)}
    A1 = {i: cnf.const32(b13.Av1[i]) for i in range(17, 22)}
    E0 = {21: cnf.const32(b13.Ev0[21])}; E1 = {21: cnf.const32(b13.Ev1[21])}
    for i in range(11, 21):
        E0[i] = cnf.vec()
        E1[i] = E0[i] if b13.dE_v2[i] == 0 else cnf.add2(E0[i], cnf.const32(b13.dE_v2[i]))
    for i in range(7, 17):
        A0[i] = cnf.vec()
        A1[i] = A0[i] if b13.dA_v2[i] == 0 else cnf.add2(A0[i], cnf.const32(b13.dA_v2[i]))
    cnf.eq_bit(E0[12][30], cnf.ZERO)
    for b in range(32):
        if (x20_v2 >> b) & 1:
            cnf.eq_bit(E0[20][b], cnf.ONE if ((b13.Ev0[20] >> b) & 1) else cnf.ZERO)
        else:
            cnf.eq_bit(E0[20][b], E1[20][b])
    cnf.eq32(cnf.CH(E1[21], E1[20], E1[19]),
             cnf.add2(cnf.CH(E0[21], E0[20], E0[19]), cnf.const32(dch18_v2)))

    if force_new_e19_20:
        # Force (E20, E19) != (Ev0[20], Ev0[19]) to explore genuinely new FreeE19..20 branches!
        blk = []
        for idx in (20, 19):
            v0 = b13.Ev0[idx]
            for b in range(32):
                blk.append(-E0[idx][b] if ((v0 >> b) & 1) else E0[idx][b])
        cnf.cl.append(blk)

    for idx in range(11, 21):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(b13.dW_mod[9])]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(b13.dW_mod[10])]))

    for r in (11, 12, 16, 17):
        xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
        w0 = cnf.vec()
        w1 = e13.make_xor_twin(cnf, w0, xw, b13.dW_mod[r])
        for b in range(32):
            if (s0m >> b) & 1: e13.add_lin_s0_bit(cnf, w0, b, (s0v >> b) & 1)
            if (s1m >> b) & 1: e13.add_lin_s1_bit(cnf, w0, b, (s1v >> b) & 1)
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        for A, E, W in ((A0, E0, w0), (A1, E1, w1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W]))

    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    mm = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
    # Sinz at_most_k
    k = diff_max; n = 32
    s = [[cnf.var() for _ in range(k)] for _ in range(n - 1)]
    cnf.cl.append([-mm[0], s[0][0]])
    for j in range(1, k): cnf.cl.append([-s[0][j]])
    for i in range(1, n - 1):
        cnf.cl.append([-mm[i], s[i][0]]); cnf.cl.append([-s[i-1][0], s[i][0]])
        for j in range(1, k):
            cnf.cl.append([-mm[i], -s[i-1][j-1], s[i][j]]); cnf.cl.append([-s[i-1][j], s[i][j]])
        cnf.cl.append([-mm[i], -s[i-1][k-1]])
    cnf.cl.append([-mm[n-1], -s[n-2][k-1]])
    return cnf, A0, E0

def worker(job):
    wid, tag, diff_max, force_new, seed, budget = job
    cnf, A0, E0 = build_freeE20_linW(diff_max, force_new)
    p = f"/tmp/r39_13f_{wid}.cnf"
    mods = []
    ts = time.time()
    for k in range(30):
        rem = budget - (time.time() - ts)
        if rem < 2.0: break
        tlim = min(15, max(1, int(rem)))
        with open(p, "w") as f:
            f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
            for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
        res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", f"--seed={seed+k*37}", "-t", str(tlim), p],
                             capture_output=True, text=True)
        if res.returncode == 20:
            try: os.remove(p)
            except OSError: pass
            return f"  [m3 w{wid}] {tag:28s}: UNSAT/DONE | {len(mods):2d} models (v={cnf.nv} cl={len(cnf.cl)})", mods
        if res.returncode != 10: continue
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
        bt = tuple(g(E0[i]) for i in (20, 19, 18, 17, 16, 15, 14, 13, 12, 11))
        mods.append(bt)
        blk = []
        for idx in (20, 19, 18, 17, 16, 15, 14, 13):
            for lit in E0[idx]:
                if lit in (cnf.ZERO, cnf.ONE): continue
                v_val = vals[abs(lit)] if lit > 0 else (1 - vals[abs(lit)])
                blk.append(-lit if v_val == 1 else lit)
        cnf.cl.append(blk)
    try: os.remove(p)
    except OSError: pass
    return f"  [m3 w{wid}] {tag:28s}: BUDGET     | {len(mods):2d} models (v={cnf.nv} cl={len(cnf.cl)})", mods

if __name__ == "__main__":
    jobs = [
        (0, "FreeE20 linW diff<=3 (new)",  3, True,  101, 55.0),
        (1, "FreeE20 linW diff<=4 (all)",  4, False, 202, 55.0),
        (2, "FreeE20 linW diff<=4 (newA)", 4, True,  303, 55.0),
        (3, "FreeE20 linW diff<=4 (newB)", 4, True,  404, 55.0),
        (4, "FreeE20 linW diff<=5 (newA)", 5, True,  505, 55.0),
        (5, "FreeE20 linW diff<=5 (newB)", 5, True,  606, 55.0),
        (6, "FreeE20 linW diff<=5 (all)",  5, False, 707, 55.0),
        (7, "FreeE20 linW diff<=6 (new)",  6, True,  808, 55.0),
    ]
    seen = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        for msg, mods in ex.map(worker, jobs):
            print(msg, flush=True)
            for m in mods: seen.setdefault(m[:8], m)
    outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "freeE20_linW_bases.txt")
    with open(outp, "w") as f:
        for m in seen.values(): f.write(" ".join(f"{x:08x}" for x in m) + "\n")
    print(f"\nHarvested {len(seen)} UNIQUE FreeE18..20 bases -> {outp}")
