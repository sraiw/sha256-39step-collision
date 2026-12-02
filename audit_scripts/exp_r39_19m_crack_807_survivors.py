#!/usr/bin/env python3
"""
exp_r39_19m_crack_807_survivors.py — Targeted Strike on the 0x807... V3 Survivors!
Discovery from 19k:
  - ALL 0x7f7.../0x808... V3 tails (S1, V3#1, V3#2, V3#5, fixA#01) prove UNSAT in 0.27-0.44s on V2's A[13..16]!
  - ALL 0x807... V3 tails (matching V2's dE17=0x807d6401!) SURVIVED 19k just like CAL V2!
    Including: fixA#02 (+4.98b), fixA#03 (+4.95b), top#03 (+4.84b), top#04 (+4.84b), top#06 (+4.82b),
    and 19l#13 (hw17=7, hw14=3, dE17=807c23e1, +4.71b)!
Here we test:
  1. CAL V2 with fixA=V2 (must be SAT in <0.5s!) and freeA on r17+links AND r13..17!
  2. fixA#02 (+4.98b) and fixA#03 (+4.95b) with fixA=V2 (exact V2 A[18..21] constants!) on r17+links AND r13..17!
  3. top#03 (+4.84b), top#04 (+4.84b), top#06 (+4.82b), 19l#13 (+4.71b, hw14=3!) on r17+links (tout=45s) AND r13..17!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13e_v3_linearW_connect_m1max as e13

M = b13.M

def build_test(v3_tuple, fix_A18_21_v2=False, rounds_E=(17,), free_16=False, pin_e14_v3=False):
    v3_A0, v3_A1, v3_E0, v3_E1 = v3_tuple
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(13, 22):
        if fix_A18_21_v2 and i >= 18:
            A0[i] = cnf.const32(b13.Av0[i]); A1[i] = cnf.const32(b13.Av1[i])
            continue
        A0[i] = cnf.vec()
        if i in (14, 15, 21): A1[i] = A0[i]
        elif i >= 18:
            j = i - 18; d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            A1[i] = A0[i] if d == 0 else e13.make_xor_twin(cnf, A0[i], x, d)
        elif i == 17 or (free_16 and i == 16):
            A1[i] = cnf.vec()
        else:
            A1[i] = e13.make_xor_twin(cnf, A0[i], b13.Av0[i] ^ b13.Av1[i], b13.dA_v2[i])

    for i in range(13, 22):
        E0[i] = cnf.vec()
        if i >= 19 or (pin_e14_v3 and i == 18):
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        elif i in (17, 18) or (free_16 and i == 16):
            E1[i] = cnf.vec()
        else:
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i] ^ b13.Ev1[i], b13.dE_v2[i])

    # r=18 eqs
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    if not fix_A18_21_v2:
        dMAJ18 = (((v3_A1[0] - v3_A0[0]) & M) + 0xc0000000) & M
        cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]), cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ18)))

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
    wid, tag, kw, seed, tout = job
    cnf, A0, A1, E0, E1 = build_test(**kw)
    p = f"/tmp/r39_19m_{os.getpid()}_{wid}.cnf"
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
        extra = f" | dE17={(g(E1[21])-g(E0[21]))&M:08x} dE14={(g(E1[18])-g(E0[18]))&M:08x} dA17={(g(A1[17])-g(A0[17]))&M:08x}"
    return f"  [w{wid:2d}] {tag:48s}: {st:6s} in {dt:6.2f}s (cl={len(cnf.cl)}){extra}"

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    recs = c13.load_v3_top(os.path.join(dirp, "v3_top_tails.txt"))
    fix_tails = b13.load_tails(os.path.join(dirp, "v3_fixedAv2.txt"))
    l_recs = c13.load_v3_top(os.path.join(dirp, "v3_19l_de14zero.txt"))

    v2_a0 = [b13.Av0[i] for i in range(18, 22)]
    v2_a1 = [b13.Av1[i] for i in range(18, 22)]
    v2_e0 = [b13.Ev0[i] for i in range(18, 22)]
    v2_e1 = [b13.Ev1[i] for i in range(18, 22)]
    v2_t = (v2_a0, v2_a1, v2_e0, v2_e1)
    fa2 = (v2_a0, v2_a1, fix_tails[1][1], fix_tails[1][2]) # fixA#02 (+4.98b)
    fa3 = (v2_a0, v2_a1, fix_tails[2][1], fix_tails[2][2]) # fixA#03 (+4.95b)
    fa5 = (v2_a0, v2_a1, fix_tails[4][1], fix_tails[4][2]) # fixA#05 (+4.88b)
    t3  = (recs[2][1], recs[2][2], recs[2][3], recs[2][4]) # top#03 (+4.84b)
    t4  = (recs[3][1], recs[3][2], recs[3][3], recs[3][4]) # top#04 (+4.84b)
    t6  = (recs[5][1], recs[5][2], recs[5][3], recs[5][4]) # top#06 (+4.82b)
    l13 = (l_recs[12][1], l_recs[12][2], l_recs[12][3], l_recs[12][4]) # 19l#13 (hw17=7, hw14=3, dE17=807c23e1, +4.71b!)

    TOUT = 25
    jobs = [
        (0,  "CAL V2  fixA=V2   FULL r13..17",               dict(v3_tuple=v2_t, fix_A18_21_v2=True,  rounds_E=(13,14,15,16,17)), 101, TOUT),
        (1,  "fixA#02 (+4.98b) fixA=V2 r17+links",          dict(v3_tuple=fa2,  fix_A18_21_v2=True,  rounds_E=(17,)), 102, TOUT),
        (2,  "fixA#02 (+4.98b) fixA=V2 FULL r13..17",       dict(v3_tuple=fa2,  fix_A18_21_v2=True,  rounds_E=(13,14,15,16,17)), 103, TOUT),
        (3,  "fixA#03 (+4.95b) fixA=V2 r17+links",          dict(v3_tuple=fa3,  fix_A18_21_v2=True,  rounds_E=(17,)), 104, TOUT),
        (4,  "fixA#05 (+4.88b) fixA=V2 r17+links",          dict(v3_tuple=fa5,  fix_A18_21_v2=True,  rounds_E=(17,)), 105, TOUT),
        (5,  "fixA#02 (+4.98b) freeA   r17+links",          dict(v3_tuple=fa2,  fix_A18_21_v2=False, rounds_E=(17,)), 106, TOUT),
        (6,  "fixA#03 (+4.95b) freeA   r17+links",          dict(v3_tuple=fa3,  fix_A18_21_v2=False, rounds_E=(17,)), 107, TOUT),
        (7,  "top#03  (+4.84b) freeA   r17+links",          dict(v3_tuple=t3,   fix_A18_21_v2=False, rounds_E=(17,)), 108, TOUT),
        (8,  "top#04  (+4.84b) freeA   r17+links",          dict(v3_tuple=t4,   fix_A18_21_v2=False, rounds_E=(17,)), 109, TOUT),
        (9,  "top#06  (+4.82b) freeA   r17+links",          dict(v3_tuple=t6,   fix_A18_21_v2=False, rounds_E=(17,)), 110, TOUT),
        (10, "19l#13  (+4.71b hw14=3) freeA r17+links",     dict(v3_tuple=l13,  fix_A18_21_v2=False, rounds_E=(17,)), 111, TOUT),
        (11, "19l#13  (+4.71b hw14=3) freeA FULL r13..17",  dict(v3_tuple=l13,  fix_A18_21_v2=False, rounds_E=(13,14,15,16,17)), 112, TOUT),
    ]
    print(f"[19m] Launching 12 targeted strikes on 0x807... V3 survivors (4 threads, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg in ex.map(run_job, jobs):
            print(msg, flush=True)
    print(f"\n[19m] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
