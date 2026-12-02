#!/usr/bin/env python3
"""
exp_r39_19n_pinE14_and_partialA.py — Test pinE14=True on V2 Calibration & ALL Key 0x807... V3 Survivors!
Key finding from task-130:
  - Pinning E[18] (dE14) cuts CAL V2 from >25s to 0.34s (r17+links) and 3.49s (FULL r13..17)!
Here we test:
  1. CAL V2 with partial-A pinning (A[20..21] or A[19..21]) + pinE14=True to calibrate exact speed!
  2. ALL top 0x807... V3 survivors (top#03, top#04, top#06, top#13, fixA#02, fixA#03, 19l#13, 19l#15)
     with pinE14=True on BOTH:
       - Stage-A with EXACT xA[16]=0x04c00000 (`links 18..21 + r18`)
       - Exact r17 + links 17..21 (pinA13..16=V2, pinE14=scout!)
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_19m_crack_807_survivors as m19

M = b13.M

def build_stageA_exactx16(v3_tuple, pin_e14=True):
    """links 18..21 + r18 with dA[14]=0, dA[15]=0, EXACT xA[16]=0x04c00000 (dA[16]=0x04c00000)!"""
    v3_A0, v3_A1, v3_E0, v3_E1 = v3_tuple
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(14, 22):
        A0[i] = cnf.vec()
        if i in (14, 15, 21): A1[i] = A0[i]
        elif i == 16: A1[i] = e13.make_xor_twin(cnf, A0[i], 0x04c00000, 0x04c00000)
        elif i == 17: A1[i] = cnf.vec()
        else:
            j = i - 18; d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            A1[i] = A0[i] if d == 0 else e13.make_xor_twin(cnf, A0[i], x, d)
    for i in range(18, 22):
        E0[i] = cnf.vec()
        if i >= 19 or pin_e14:
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        else:
            E1[i] = cnf.vec()
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    dMAJ18 = (((v3_A1[0] - v3_A0[0]) & M) + 0xc0000000) & M
    cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]), cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ18)))
    for idx in range(18, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))
    return cnf, A0, A1, E0, E1

def run_job(job):
    wid, tag, builder, seed, tout = job
    cnf, A0, A1, E0, E1 = builder()
    p = f"/tmp/r39_19n_{os.getpid()}_{wid}.cnf"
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
        extra = f" | A0[18..21]={' '.join(f'{g(A0[i]):08x}' for i in range(18,22))} dE14={(g(E1[18])-g(E0[18]))&M:08x}"
    return f"  [w{wid:2d}] {tag:48s}: {st:6s} in {dt:6.2f}s (cl={len(cnf.cl)}){extra}"

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    recs = c13.load_v3_top(os.path.join(dirp, "v3_top_tails.txt"))
    fix_tails = b13.load_tails(os.path.join(dirp, "v3_fixedAv2.txt"))
    l_recs = c13.load_v3_top(os.path.join(dirp, "v3_19l_de14zero.txt"))

    v2_a0 = [b13.Av0[i] for i in range(18, 22)]; v2_a1 = [b13.Av1[i] for i in range(18, 22)]
    v2_e0 = [b13.Ev0[i] for i in range(18, 22)]; v2_e1 = [b13.Ev1[i] for i in range(18, 22)]
    v2_t = (v2_a0, v2_a1, v2_e0, v2_e1)
    fa2 = (v2_a0, v2_a1, fix_tails[1][1], fix_tails[1][2])
    fa3 = (v2_a0, v2_a1, fix_tails[2][1], fix_tails[2][2])
    t3  = (recs[2][1], recs[2][2], recs[2][3], recs[2][4])
    t4  = (recs[3][1], recs[3][2], recs[3][3], recs[3][4])
    t6  = (recs[5][1], recs[5][2], recs[5][3], recs[5][4])
    l13 = (l_recs[12][1], l_recs[12][2], l_recs[12][3], l_recs[12][4]) # hw17=7, hw14=3, dE17=807c23e1
    l15 = (l_recs[14][1], l_recs[14][2], l_recs[14][3], l_recs[14][4]) # hw17=7, hw14=3, dE17=807c2421

    TOUT = 15
    jobs = [
        (0,  "StageA-exactX16 CAL V2 (pinE14=0)",              lambda: build_stageA_exactx16(v2_t, True), 101, TOUT),
        (1,  "StageA-exactX16 top#03 (+4.84b) pinE14=T",      lambda: build_stageA_exactx16(t3,   True), 102, TOUT),
        (2,  "StageA-exactX16 top#04 (+4.84b) pinE14=T",      lambda: build_stageA_exactx16(t4,   True), 103, TOUT),
        (3,  "StageA-exactX16 top#06 (+4.82b) pinE14=T",      lambda: build_stageA_exactx16(t6,   True), 104, TOUT),
        (4,  "StageA-exactX16 fixA#02 (+4.98b) pinE14=T",     lambda: build_stageA_exactx16(fa2,  True), 105, TOUT),
        (5,  "StageA-exactX16 19l#13 (+4.71b hw14=3) pinE14", lambda: build_stageA_exactx16(l13,  True), 106, TOUT),
        (6,  "r17+links top#03 (+4.84b) freeA pinE14=T",      lambda: m19.build_test(t3,  False, (17,), False, True), 107, TOUT),
        (7,  "r17+links top#04 (+4.84b) freeA pinE14=T",      lambda: m19.build_test(t4,  False, (17,), False, True), 108, TOUT),
        (8,  "r17+links top#06 (+4.82b) freeA pinE14=T",      lambda: m19.build_test(t6,  False, (17,), False, True), 109, TOUT),
        (9,  "r17+links fixA#02 (+4.98b) freeA pinE14=T",     lambda: m19.build_test(fa2, False, (17,), False, True), 110, TOUT),
        (10, "r17+links 19l#13 (+4.71b hw14=3) freeA pinE14", lambda: m19.build_test(l13, False, (17,), False, True), 111, TOUT),
        (11, "r17+links 19l#15 (+4.72b hw14=3) freeA pinE14", lambda: m19.build_test(l15, False, (17,), False, True), 112, TOUT),
    ]
    print(f"[19n] Testing StageA-exactX16 & r17+links with pinE14=True (4 threads, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg in ex.map(run_job, jobs):
            print(msg, flush=True)
    print(f"\n[19n] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
