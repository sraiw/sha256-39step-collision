#!/usr/bin/env python3
"""
exp_r39_19b_calib_horizon.py — Exact Solvability Horizon Calibration on Known-SAT V2 & 5-Round Left Half!
Measures:
  1. Full r=8..17 (W_LIN, V2 A[18..21] fixed & unpinned) with 1, 2, 3, 4, 5 middle rounds freed!
     Crucially tests UNLOCKING dA[14] and dA[15] (not hardcoded to 0)!
  2. 5-round Left Half (r=8..12, idx=12..16) speed:
     - Hitting exact V2 (dA[14..16], dE[14..16]) from scratch
     - Generating NEW sparse (dA[14..16], dE[14..16]) frontiers != V2!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_16a_v3_unpinned_bridge as a16

M = b13.M

def build_full_v2_ablation(free_idxs, fix_A18_21=True, hw_caps=None):
    """Full r=8..17 with V2 tail (E19..21 diffs pinned, A18..21 fixed or diff-pinned) and free_idxs completely FREE!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        if fix_A18_21 and i >= 18:
            A0[i] = cnf.const32(b13.Av0[i]); A1[i] = cnf.const32(b13.Av1[i])
            continue
        A0[i] = cnf.vec()
        if i <= 11 or i == 21:
            A1[i] = A0[i]
        elif i == 12:
            A1[i] = e13.make_xor_twin(cnf, A0[i], 0x40000000, 0x40000000)
        elif i in free_idxs:
            A1[i] = cnf.vec()
        else:
            d = b13.dA_v2[i]; x = b13.Av0[i] ^ b13.Av1[i]
            A1[i] = A0[i] if d == 0 else e13.make_xor_twin(cnf, A0[i], x, d)

    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i == 11:
            E1[i] = E0[i]
        elif i == 12:
            E1[i] = e13.make_xor_twin(cnf, E0[i], 0x40000000, 0x40000000)
        elif i in free_idxs or i == 18:
            E1[i] = cnf.vec()
        else:
            d = b13.dE_v2[i]; x = b13.Ev0[i] ^ b13.Ev1[i]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)

    # r=18 exact eq
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    if not fix_A18_21:
        dMAJ18 = (b13.dA_v2[18] + 0xc0000000) & M
        cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]), cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ18)))

    for idx in range(11, 22):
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

    if hw_caps:
        for arr, idx, cap in hw_caps:
            if arr == 'A': a16.hw_bound(cnf, A0[idx], A1[idx], cap)
            else: a16.hw_bound(cnf, E0[idx], E1[idx], cap)
    return cnf, A0, A1, E0, E1

def build_left_half(target_v2=True, sparse_new=False):
    """5-round Left Half r=8..12 (idx=11..16)."""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 17):
        A0[i] = cnf.vec()
        if i <= 11: A1[i] = A0[i]
        elif i == 12: A1[i] = e13.make_xor_twin(cnf, A0[i], 0x40000000, 0x40000000)
        elif target_v2 and i in (14, 15, 16):
            d = b13.dA_v2[i]
            A1[i] = A0[i] if d == 0 else cnf.add2(A0[i], cnf.const32(d))
        else:
            A1[i] = cnf.vec()
    for i in range(11, 17):
        E0[i] = cnf.vec()
        if i == 11: E1[i] = E0[i]
        elif i == 12: E1[i] = e13.make_xor_twin(cnf, E0[i], 0x40000000, 0x40000000)
        elif target_v2 and i in (14, 15, 16):
            E1[i] = cnf.add2(E0[i], cnf.const32(b13.dE_v2[i]))
        else:
            E1[i] = cnf.vec()
    if sparse_new:
        a16.hw_bound(cnf, A0[14], A1[14], 0)
        a16.hw_bound(cnf, A0[15], A1[15], 0)
        a16.hw_bound(cnf, A0[16], A1[16], 3)
        a16.hw_bound(cnf, E0[15], E1[15], 4)
        a16.hw_bound(cnf, E0[16], E1[16], 5)
        # Ban exact V2 dE[16] = 0x3c3e0000
        d16 = cnf.add2(E1[16], cnf.add2([ -x for x in E0[16] ], cnf.const32(1)))
        # easier: ban E0[16]^E1[16] == xE_v2[16]
        xv = b13.Ev0[16] ^ b13.Ev1[16]
        x16 = [cnf.xor2(E0[16][b], E1[16][b]) for b in range(32)]
        cnf.cl.append([(-x16[b] if ((xv>>b)&1) else x16[b]) for b in range(32)])

    for idx in range(11, 17):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(b13.dW_mod[9])]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(b13.dW_mod[10])]))

    for r in (11, 12):
        xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
        w0 = cnf.vec()
        w1 = e13.make_xor_twin(cnf, w0, xw, b13.dW_mod[r])
        for b in range(32):
            if (s0m >> b) & 1: e13.add_lin_s0_bit(cnf, w0, b, (s0v >> b) & 1)
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        for A, E, W in ((A0, E0, w0), (A1, E1, w1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W]))
    return cnf, A0, A1, E0, E1

def run_job(job):
    wid, tag, builder, seed, tout = job
    cnf, A0, A1, E0, E1 = builder()
    p = f"/tmp/r39_19b_{os.getpid()}_{wid}.cnf"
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
        if 16 in A0:
            da = " ".join(f"{(g(A1[i])-g(A0[i]))&M:08x}" for i in range(13, 17))
            de = " ".join(f"{(g(E1[i])-g(E0[i]))&M:08x}" for i in range(13, 17))
            extra = f" | dA13..16=({da}) dE13..16=({de})"
    return f"  [w{wid}] {tag:46s}: {st:6s} in {dt:6.2f}s (v={cnf.nv:5d} cl={len(cnf.cl):6d}){extra}"

def main():
    TOUT = 20
    jobs = [
        (0, "V2 full: free={17} (1 rd)",                lambda: build_full_v2_ablation({17}, True), 101, TOUT),
        (1, "V2 full: free={16,17} (2 rds)",             lambda: build_full_v2_ablation({16,17}, True), 202, TOUT),
        (2, "V2 full: free={15,16,17} (3 rds, A15 F)",   lambda: build_full_v2_ablation({15,16,17}, True), 303, TOUT),
        (3, "V2 full: free={14,15,16,17} (4 rds)",       lambda: build_full_v2_ablation({14,15,16,17}, True), 404, TOUT),
        (4, "V2 full: free={15,16,17}+hwCaps",           lambda: build_full_v2_ablation({15,16,17}, True, [('A',15,2),('A',16,4),('E',15,5),('E',16,6)]), 505, TOUT),
        (5, "V2 full: free={13..17} ALL MID FREE!",      lambda: build_full_v2_ablation({13,14,15,16,17}, True), 606, TOUT),
        (6, "LEFT r=8..12: hit exact V2 mod d14..16",    lambda: build_left_half(target_v2=True, sparse_new=False), 707, TOUT),
        (7, "LEFT r=8..12: NEW sparse dA14=15=0 !=V2!",  lambda: build_left_half(target_v2=False, sparse_new=True), 808, TOUT),
    ]
    print(f"[19b] Calibrating CaDiCaL horizon on V2 & Left Half (4 threads, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg in ex.map(run_job, jobs):
            print(msg, flush=True)
    print(f"\n[19b] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
