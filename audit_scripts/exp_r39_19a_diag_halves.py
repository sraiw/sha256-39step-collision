#!/usr/bin/env python3
"""
exp_r39_19a_diag_halves.py — Rapid 4-core diagnostic of:
  1. Right-half (r=13..17) status for V3#3, V3#4, S1-hw7 d16free (what happened in 16d?)
  2. Right-half (r=13..17) when dA[14], dA[15] are UNLOCKED (no artificial dA[14]=dA[15]=0!)
  3. Full r=8..17 bridge on V2 CAL and V3#1 / S1-hw7 with dA[14], dA[15] UNLOCKED!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_14a_v3_allout_m1max as a14
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_16c_v3_righthalf_proof as c16

M = b13.M

def build_right_half_flex(specific_v3=None, fix_A18_21=False,
                          lock_da14_15=False, lock_left_v2=False, lock_16_v2=False,
                          hw17_max=6, hw16_max=3, hw15_max=4,
                          use_linW=True, hw_left_cap=None):
    """5-round Right Half r=13..17 (idx=17..21) with controllable locks on idx=13..16."""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}

    for i in range(13, 22):
        if fix_A18_21 and i >= 18:
            A0[i] = cnf.const32(b13.Av0[i]); A1[i] = cnf.const32(b13.Av1[i])
            continue
        A0[i] = cnf.vec()
        if i == 21:
            A1[i] = A0[i]
        elif i in (14, 15) and lock_da14_15:
            A1[i] = A0[i]
        elif i == 13 and lock_left_v2:
            A1[i] = e13.make_xor_twin(cnf, A0[i], b13.Av0[13] ^ b13.Av1[13], b13.dA_v2[13])
        elif i == 16 and lock_16_v2:
            A1[i] = e13.make_xor_twin(cnf, A0[i], b13.Av0[16] ^ b13.Av1[16], b13.dA_v2[16])
        elif i >= 18 and specific_v3 is not None:
            v3_A0, v3_A1, _, _ = specific_v3
            j = i - 18; d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            A1[i] = A0[i] if d == 0 else e13.make_xor_twin(cnf, A0[i], x, d)
        else:
            A1[i] = cnf.vec()

    for i in range(13, 22):
        E0[i] = cnf.vec()
        if i in (13, 14, 15) and lock_left_v2:
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i] ^ b13.Ev1[i], b13.dE_v2[i])
        elif i == 16 and lock_16_v2:
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[16] ^ b13.Ev1[16], b13.dE_v2[16])
        elif i >= 19 and specific_v3 is not None:
            _, _, v3_E0, v3_E1 = specific_v3
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        else:
            E1[i] = cnf.vec()

    # Exact r=18 equations: dE18=0, dA18=-2^30
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    if not fix_A18_21:
        cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
                 cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0xc0000000)]))

    if specific_v3 is None:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
        a16.hw_bound(cnf, E0[20], E1[20], hw16_max)
        a16.hw_bound(cnf, E0[19], E1[19], hw15_max)

    if hw_left_cap is not None:
        for i in (14, 15, 16):
            a16.hw_bound(cnf, A0[i], A1[i], hw_left_cap)
            a16.hw_bound(cnf, E0[i], E1[i], hw_left_cap)

    # State links idx = 17..21
    for idx in range(17, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # r=13, 14, 15 (dW=0)
    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    # r=16, 17 (exact T23 W16, W17)
    for r in (16, 17):
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        w0 = cnf.vec()
        if use_linW:
            xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
            w1 = e13.make_xor_twin(cnf, w0, xw, b13.dW_mod[r])
            for b in range(32):
                if (s0m >> b) & 1: e13.add_lin_s0_bit(cnf, w0, b, (s0v >> b) & 1)
                if (s1m >> b) & 1: e13.add_lin_s1_bit(cnf, w0, b, (s1v >> b) & 1)
        else:
            w1 = cnf.add2(w0, cnf.const32(b13.dW_mod[r]))
            if r == 16:
                cnf.eq32(cnf.s0(w1), cnf.add2(cnf.s0(w0), cnf.const32(b13.ds0_16)))
                cnf.eq32(cnf.s1(w1), cnf.add2(cnf.s1(w0), cnf.const32(b13.ds1_16)))
            if r == 17:
                cnf.eq32(cnf.s0(w1), cnf.add2(cnf.s0(w0), cnf.const32(b13.ds0_17)))
                cnf.eq32(cnf.s1(w1), cnf.add2(cnf.s1(w0), cnf.const32(b13.ds1_17)))
        for A, E, W in ((A0, E0, w0), (A1, E1, w1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W]))

    return cnf, A0, A1, E0, E1

def solve_job(job):
    wid, tag, builder, seed, tout = job
    cnf, A0, A1, E0, E1 = builder()
    p = f"/tmp/r39_19a_{os.getpid()}_{wid}.cnf"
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
    if res.returncode != 10:
        return f"  [w{wid}] {tag:50s}: {st:6s} in {dt:6.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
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
    da_str = " ".join(f"{(sA1[i]-sA0[i])&M:08x}" for i in range(13, 18))
    de_str = " ".join(f"{(sE1[i]-sE0[i])&M:08x}" for i in range(13, 18))
    return (f"  [w{wid}] {tag:50s}: SAT!!! in {dt:6.2f}s (v={cnf.nv} cl={len(cnf.cl)})\n"
            f"        dA[13..17]={da_str}\n        dE[13..17]={de_str}"), (tag, sA0, sA1, sE0, sE1)

def main():
    tails_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "v3_top_tails.txt")
    recs = c13.load_v3_top(tails_path)
    s1 = a14.make_shortcut1_tuple()
    r1 = (recs[0][1], recs[0][2], recs[0][3], recs[0][4])
    r3 = (recs[2][1], recs[2][2], recs[2][3], recs[2][4])
    r4 = (recs[3][1], recs[3][2], recs[3][3], recs[3][4])

    TOUT = 25
    jobs = [
        # 1. Check 16d's unsaved cases: V3#3, V3#4, S1 d16free!
        (0, "RH V3#3 pin14..16 (linW, lock dA14=15=0)",
         lambda: build_right_half_flex(specific_v3=r3, lock_da14_15=True, lock_left_v2=True, lock_16_v2=True, use_linW=True), 101, TOUT),
        (1, "RH V3#4 pin14..16 (linW, lock dA14=15=0)",
         lambda: build_right_half_flex(specific_v3=r4, lock_da14_15=True, lock_left_v2=True, lock_16_v2=True, use_linW=True), 202, TOUT),
        (2, "RH S1-hw7 pin14..15 d16FREE (lock dA14=15=0)",
         lambda: build_right_half_flex(specific_v3=s1, lock_da14_15=True, lock_left_v2=True, lock_16_v2=False, use_linW=True), 303, TOUT),
        # 2. UNLOCK dA[14], dA[15] keeping dE[13..15]=V2 or ALL FREE!
        (3, "RH V3#1 UNLOCK dA14..16 (E13..15=V2, d16F)",
         lambda: build_right_half_flex(specific_v3=r1, lock_da14_15=False, lock_left_v2=True, lock_16_v2=False, use_linW=True), 404, TOUT),
        (4, "RH V3#1 ALL-LEFT-FREE (dA/dE[13..16] FREE!)",
         lambda: build_right_half_flex(specific_v3=r1, lock_da14_15=False, lock_left_v2=False, lock_16_v2=False, use_linW=True), 505, TOUT),
        (5, "RH S1-hw7 ALL-LEFT-FREE (dA/dE[13..16] FREE!)",
         lambda: build_right_half_flex(specific_v3=s1, lock_da14_15=False, lock_left_v2=False, lock_16_v2=False, use_linW=True), 606, TOUT),
        (6, "RH V3#1 UNLOCK dA14..15 ONLY (A13,E13..16,A16=V2!)",
         lambda: build_right_half_flex(specific_v3=r1, lock_da14_15=False, lock_left_v2=True, lock_16_v2=True, use_linW=True), 707, TOUT),
        (7, "RH S1-hw7 UNLOCK dA14..15 ONLY (A13,E13..16,A16=V2!)",
         lambda: build_right_half_flex(specific_v3=s1, lock_da14_15=False, lock_left_v2=True, lock_16_v2=True, use_linW=True), 808, TOUT),
    ]
    print(f"[19a] Running 8 right-half diagnostics (4 threads, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg, _ in ex.map(solve_job, jobs):
            print(msg, flush=True)
    print(f"\n[19a] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
