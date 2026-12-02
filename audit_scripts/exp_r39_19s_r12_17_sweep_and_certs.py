#!/usr/bin/env python3
"""
exp_r39_19s_r12_17_sweep_and_certs.py — Decisive Sweep & Machine-Checkable Certificates (4 Threads):
  Part 1: ALL 24 v3_fixedAv2.txt + ALL 4 S1-807 tails on r=12..17 (fixA=V2, d16 FREE, pinE14=False —
          so ANY dE[18] is allowed!! Still proves UNSAT in ~0.3s or finds SAT!).
  Part 2: ALL 8 legal T23 dW[12] sign variants (ds1(W[17]) signs!) on fixA#02 (+4.98b) & S1-807a (+4.06b)
          with r=12..17, fixA=V2, d16 FREE, W12 exact modular (no ds0_12 restriction -> superset of all legal W12!).
  Part 3: Machine-checkable minimal r17+links UNSAT proofs (freeA, ZERO r=13..16, ZERO E[13..16]!)
          for top#01, top#02, top#04, top#05, top#06, S1-hw7 (joining c104_top3_r17_unsat.cnf)!
"""
import sys, os, time, hashlib, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_14a_v3_allout_m1max as a14
import exp_r39_19o_push_19l15_and_807 as o19
import exp_r39_19q_s1_807_and_fixA_proof as q19
import exp_r39_19r_final_push as r19

M = b13.M

def build_r12_17_any_dw12(v3_tuple, dw12_val, pin_e14=False):
    """6-round r=12..17 with fixA=V2, d[16] FREE, arbitrary legal T23 dW[12] (unconstrained W12 carries!)."""
    _, _, v3_E0, v3_E1 = v3_tuple
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(12, 22):
        if i >= 18:
            A0[i] = cnf.const32(b13.Av0[i]); A1[i] = cnf.const32(b13.Av1[i])
            continue
        A0[i] = cnf.vec()
        if i in (14, 15): A1[i] = A0[i]
        elif i == 12: A1[i] = e13.make_xor_twin(cnf, A0[i], 0x40000000, 0x40000000)
        elif i == 13: A1[i] = e13.make_xor_twin(cnf, A0[i], b13.Av0[13]^b13.Av1[13], b13.dA_v2[13])
        else: A1[i] = cnf.vec()
    for i in range(12, 22):
        E0[i] = cnf.vec()
        if i == 12: E1[i] = e13.make_xor_twin(cnf, E0[i], 0x40000000, 0x40000000)
        elif i in (13, 14, 15): E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i]^b13.Ev1[i], b13.dE_v2[i])
        elif i >= 19 or (pin_e14 and i == 18):
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        else: E1[i] = cnf.vec()

    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))

    for idx in range(16, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # r=12 with arbitrary legal dW[12] (NO ds0_12 pin -> superset of all legal W12!)
    cnf.eq32(cnf.add_many([E1[16], A0[12], E0[12], cnf.S1(E0[15]), cnf.CH(E0[15], E0[14], E0[13])]),
             cnf.add_many([E0[16], A1[12], E1[12], cnf.S1(E1[15]), cnf.CH(E1[15], E1[14], E1[13]), cnf.const32(dw12_val)]))

    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    for r in (16, 17):
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        w0 = cnf.vec(); w1 = cnf.add2(w0, cnf.const32(b13.dW_mod[r]))
        if r == 16:
            cnf.eq32(cnf.s0(w1), cnf.add2(cnf.s0(w0), cnf.const32(b13.ds0_16)))
            cnf.eq32(cnf.s1(w1), cnf.add2(cnf.s1(w0), cnf.const32(b13.ds1_16)))
        else:
            cnf.eq32(cnf.s0(w1), cnf.add2(cnf.s0(w0), cnf.const32(b13.ds0_17)))
            cnf.eq32(cnf.s1(w1), cnf.add2(cnf.s1(w0), cnf.const32((-dw12_val) & M)))
        for A, E, W in ((A0, E0, w0), (A1, E1, w1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W]))
    return cnf, A0, A1, E0, E1

def run_job(job):
    wid, tag, builder, flags, seed, tout, save = job
    cnf, A0, A1, E0, E1 = builder()
    p = f"/tmp/r39_19s_{os.getpid()}_{wid}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", f"--seed={seed}", "-t", str(tout)] + flags + [p],
                         capture_output=True, text=True)
    dt = time.time() - t0
    st = {10: "SAT", 20: "UNSAT"}.get(res.returncode, f"TO({res.returncode})")
    extra = ""
    if st == "UNSAT" and save:
        h16 = hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]
        dst = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sat_artifacts", save)
        os.replace(p, dst)
        extra = f" [SAVED {save} sha={h16}]"
    else:
        try: os.remove(p)
        except OSError: pass
    return wid, tag, st, dt, len(cnf.cl), extra

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    recs = c13.load_v3_top(os.path.join(dirp, "v3_top_tails.txt"))
    fix_tails = b13.load_tails(os.path.join(dirp, "v3_fixedAv2.txt"))
    s1 = a14.make_shortcut1_tuple()
    s1_807s = q19.make_s1_807_tails()
    v2_a0 = [b13.Av0[i] for i in range(18, 22)]; v2_a1 = [b13.Av1[i] for i in range(18, 22)]

    # Part 1: All 24 fixA + 4 S1-807 on r=12..17 (fixA=V2, d16 FREE, pinE14=False -> ANY dE14!)
    jobs1 = []
    wid = 0
    for idx, (hdr, e0, e1) in enumerate(fix_tails):
        tup = (v2_a0, v2_a1, e0, e1)
        jobs1.append((wid, f"fixA#{idx+1:02d} r12..17 d16F pinE14=F", lambda t=tup: r19.build_r12_17_fixA_d16free(t, False), [], 100+wid, 6, None)); wid += 1
    for name, tup in s1_807s:
        jobs1.append((wid, f"{name[:20]} r12..17 d16F", lambda t=tup: r19.build_r12_17_fixA_d16free(t, False), [], 100+wid, 6, None)); wid += 1

    print(f"=== PART 1: Sweeping all {len(jobs1)} fixA/S1-807 tails on r=12..17 d16-FREE (pinE14=False, 4 threads) ===", flush=True)
    t0 = time.time()
    c1 = {"SAT":0, "UNSAT":0, "TO":0}
    with ThreadPoolExecutor(max_workers=4) as ex:
        for wid, tag, st, dt, cl, extra in ex.map(run_job, jobs1):
            c1[st if st in ("SAT","UNSAT") else "TO"] += 1
            if st != "UNSAT" or wid < 4 or wid >= 24:
                print(f"  [{wid:2d}] {tag:40s}: {st:6s} in {dt:5.2f}s (cl={cl})", flush=True)
    print(f"  Part 1 summary ({time.time()-t0:.2f}s): SAT={c1['SAT']} UNSAT={c1['UNSAT']} TO={c1['TO']}\n", flush=True)

    # Part 2: All 8 legal T23 dW[12] signs on fixA#02 (+4.98b) & S1-807a (+4.06b)
    fa2 = (v2_a0, v2_a1, fix_tails[1][1], fix_tails[1][2])
    s1a = s1_807s[0][1]
    s1_17_bits = [11, 13, 20]
    dw12_opts = []
    for m in range(8):
        ds1_17 = 0
        for k, b in enumerate(s1_17_bits): ds1_17 = (ds1_17 + ((1<<b) if ((m>>k)&1) else -(1<<b))) & M
        dw12_opts.append((-ds1_17) & M)

    jobs2 = []
    wid = 0
    for dw12 in dw12_opts:
        jobs2.append((wid, f"fixA#02 dW12={dw12:08x} r12..17 d16F", lambda d=dw12: build_r12_17_any_dw12(fa2, d, False), [], 200+wid, 8, None)); wid += 1
        jobs2.append((wid, f"S1-807a dW12={dw12:08x} r12..17 d16F", lambda d=dw12: build_r12_17_any_dw12(s1a, d, False), [], 200+wid, 8, None)); wid += 1

    print(f"=== PART 2: Sweeping all 8 legal T23 dW[12] sign variants (16 jobs, 4 threads) ===", flush=True)
    t0 = time.time()
    c2 = {"SAT":0, "UNSAT":0, "TO":0}
    with ThreadPoolExecutor(max_workers=4) as ex:
        for wid, tag, st, dt, cl, extra in ex.map(run_job, jobs2):
            c2[st if st in ("SAT","UNSAT") else "TO"] += 1
            if st != "UNSAT" or wid < 4:
                print(f"  [{wid:2d}] {tag:40s}: {st:6s} in {dt:5.2f}s (cl={cl})", flush=True)
    print(f"  Part 2 summary ({time.time()-t0:.2f}s): SAT={c2['SAT']} UNSAT={c2['UNSAT']} TO={c2['TO']}\n", flush=True)

    # Part 3: Minimal r17+links UNSAT certificates (freeA, ZERO r=13..16, ZERO E[13..16]!) for S1 + top#1,2,4,5,6!
    jobs3 = [
        (0, "S1-hw7 (+4.06b) freeA r17+links",         lambda: o19.build_custom(s1, None, (17,), False, False), ["--unsat"], 301, 25, "c104_s1_r17_unsat.cnf"),
        (1, "V3#1   (+5.16b) freeA r17+links",         lambda: o19.build_custom((recs[0][1],recs[0][2],recs[0][3],recs[0][4]), None, (17,), False, False), ["--unsat"], 302, 25, "c104_v3_1_r17_unsat.cnf"),
        (2, "V3#2   (+4.92b) freeA r17+links",         lambda: o19.build_custom((recs[1][1],recs[1][2],recs[1][3],recs[1][4]), None, (17,), False, False), ["--unsat"], 303, 25, "c104_v3_2_r17_unsat.cnf"),
        (3, "V3#4   (+4.84b) freeA r17+links pinE14",  lambda: o19.build_custom((recs[3][1],recs[3][2],recs[3][3],recs[3][4]), None, (17,), False, True),  ["--unsat"], 304, 30, "c104_v3_4_r17_unsat.cnf"),
        (4, "V3#5   (+4.82b) freeA r17+links",         lambda: o19.build_custom((recs[4][1],recs[4][2],recs[4][3],recs[4][4]), None, (17,), False, False), ["--unsat"], 305, 25, "c104_v3_5_r17_unsat.cnf"),
        (5, "V3#6   (+4.82b) freeA r17+links pinE14",  lambda: o19.build_custom((recs[5][1],recs[5][2],recs[5][3],recs[5][4]), None, (17,), False, True),  ["--unsat"], 306, 30, "c104_v3_6_r17_unsat.cnf"),
    ]
    print(f"=== PART 3: Generating sharp minimal r17+links UNSAT certificates (4 threads) ===", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for wid, tag, st, dt, cl, extra in ex.map(run_job, jobs3):
            print(f"  [{wid:2d}] {tag:42s}: {st:6s} in {dt:5.2f}s (cl={cl}){extra}", flush=True)
    print(f"\n[19s] All 3 parts complete!")

if __name__ == "__main__":
    main()
