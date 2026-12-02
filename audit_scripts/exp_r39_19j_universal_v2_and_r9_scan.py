#!/usr/bin/env python3
"""
exp_r39_19j_universal_v2_and_r9_scan.py — Two Decisive Tests in One 25s Run (4 Threads):
  Part A: Universal V2 A-Side Obstruction Check on ONLY `r17 + links 17..21` (~27k clauses):
    - Can ANY hw(xE[21]) <= 7 (or <= 6) V3 tail (with FREE A[18..21]!) survive V2's (A13..A16)?
    - Does relaxing xA[13], xA[16] to modular-only (pin_x=False) make V3#1 / S1 SAT or UNSAT?
  Part B: Backward Right-Half Solve from V3#1 (+5.16b) & S1-hw7 (+4.06b) pinning ONLY r=9 (dE13, dA13)
          + dA[14]=dA[15]=0, leaving dA[16] & dE[14..16] FREE (and testing sparse caps on dA[16])!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_14a_v3_allout_m1max as a14
import exp_r39_16a_v3_unpinned_bridge as a16

M = b13.M

def build_probe(v3_tuple=None, pin_A13=True, pin_A16=True, lock_A14_15=True,
                pin_E13=False, pin_x=True, rounds_E=(17,),
                hw_A16_cap=None, hw_E16_cap=None, hw17_max=7, enforce_r19_20=False,
                de19_val=0xfff80020, dA13_val=None, dE13_val=None):
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    da13 = b13.dA_v2[13] if dA13_val is None else dA13_val
    de13 = b13.dE_v2[13] if dE13_val is None else dE13_val
    xa13 = (b13.Av0[13]^b13.Av1[13]) if dA13_val is None else None
    xe13 = (b13.Ev0[13]^b13.Ev1[13]) if dE13_val is None else None

    for i in range(13, 22):
        A0[i] = cnf.vec()
        if i == 21: A1[i] = A0[i]
        elif i >= 18 and v3_tuple is not None:
            v3_A0, v3_A1, _, _ = v3_tuple
            j = i - 18; d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            A1[i] = A0[i] if d == 0 else e13.make_xor_twin(cnf, A0[i], x, d)
        elif i in (14, 15) and lock_A14_15:
            A1[i] = A0[i]
        elif i == 13 and pin_A13:
            if pin_x and xa13 is not None: A1[i] = e13.make_xor_twin(cnf, A0[i], xa13, da13)
            else: A1[i] = cnf.add2(A0[i], cnf.const32(da13))
        elif i == 16 and pin_A16:
            d = b13.dA_v2[16]; x = b13.Av0[16] ^ b13.Av1[16]
            A1[i] = e13.make_xor_twin(cnf, A0[i], x, d) if pin_x else cnf.add2(A0[i], cnf.const32(d))
        else:
            A1[i] = cnf.vec()

    for i in range(13, 22):
        E0[i] = cnf.vec()
        if i >= 19 and v3_tuple is not None:
            _, _, v3_E0, v3_E1 = v3_tuple
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        elif i == 13 and pin_E13:
            if pin_x and xe13 is not None: E1[i] = e13.make_xor_twin(cnf, E0[i], xe13, de13)
            else: E1[i] = cnf.add2(E0[i], cnf.const32(de13))
        else:
            E1[i] = cnf.vec()

    # Exact r=18 eqs
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
             cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0xc0000000)]))

    if v3_tuple is None:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
        a16.hw_bound(cnf, E0[20], E1[20], 3)
        a16.hw_bound(cnf, E0[19], E1[19], 4)

    if enforce_r19_20:
        E0_22 = cnf.vec(); E1_22 = E0_22
        E0_23 = cnf.vec(); E1_23 = e13.make_xor_twin(cnf, E0_23, 0x00080020, de19_val)
        cnf.eq32(cnf.add_many([A1[19], E1[19], cnf.CH(E1_22, E1[21], E1[20])]),
                 cnf.add_many([A0[19], E0[19], cnf.CH(E0_22, E0[21], E0[20]), cnf.const32(de19_val)]))
        cnf.eq32(cnf.add_many([A1[20], E1[20], cnf.S1(E1_23), cnf.CH(E1_23, E1_22, E1[21])]),
                 cnf.add_many([A0[20], E0[20], cnf.S1(E0_23), cnf.CH(E0_23, E0_22, E0[21]), cnf.const32(0xfcff0000)]))

    if hw_A16_cap is not None: a16.hw_bound(cnf, A0[16], A1[16], hw_A16_cap)
    if hw_E16_cap is not None: a16.hw_bound(cnf, E0[16], E1[16], hw_E16_cap)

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
    wid, tag, builder, seed, tout = job
    cnf, A0, A1, E0, E1 = builder()
    p = f"/tmp/r39_19j_{os.getpid()}_{wid}.cnf"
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
        hw17 = bin(g(E0[21])^g(E1[21])).count("1")
        hwA16 = bin(g(A0[16])^g(A1[16])).count("1")
        extra = f" | hw17={hw17} hwA16={hwA16} dA16={(g(A1[16])-g(A0[16]))&M:08x} dE17={(g(E1[21])-g(E0[21]))&M:08x}"
    return f"  [w{wid:2d}] {tag:50s}: {st:6s} in {dt:6.2f}s (cl={len(cnf.cl)}){extra}"

def main():
    tails_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "v3_top_tails.txt")
    recs = c13.load_v3_top(tails_path)
    s1 = a14.make_shortcut1_tuple()
    r1 = (recs[0][1], recs[0][2], recs[0][3], recs[0][4])

    TOUT = 20
    jobs = [
        # Part A: Universal V2 A-side obstruction check!
        (0,  "V2 A13..16(mod-only!) -> V3#1 r17+links",        lambda: build_probe(r1, True, True, True, False, False, (17,)), 101, TOUT),
        (1,  "V2 A13..16(mod-only!) -> S1   r17+links",        lambda: build_probe(s1, True, True, True, False, False, (17,)), 102, TOUT),
        (2,  "V2 A13..16(pinX) -> ALL-V3 hw17<=6 r19/20 r17",  lambda: build_probe(None, True, True, True, False, True, (17,), hw17_max=6, enforce_r19_20=True), 103, TOUT),
        (3,  "V2 A13..16(pinX) -> ALL-V3 hw17<=7 r19/20 r17",  lambda: build_probe(None, True, True, True, False, True, (17,), hw17_max=7, enforce_r19_20=True), 104, TOUT),
        # Part B: Backward solve pinning ONLY r=9 (A13, E13) + A14=A15=0, dA16 FREE!
        (4,  "V3#1 pin ONLY A13=V2, A14=15=0, A16 FREE (r17)", lambda: build_probe(r1, True, False, True, False, True, (17,)), 105, TOUT),
        (5,  "V3#1 pin ONLY A13=V2, A14=15=0, hwA16<=4 (r17)", lambda: build_probe(r1, True, False, True, False, True, (17,), hw_A16_cap=4), 106, TOUT),
        (6,  "V3#1 pin A13,E13=V2, A14=15=0, FULL r13..17!",   lambda: build_probe(r1, True, False, True, True,  True, (13,14,15,16,17)), 107, TOUT),
        (7,  "S1   pin A13,E13=V2, A14=15=0, FULL r13..17!",   lambda: build_probe(s1, True, False, True, True,  True, (13,14,15,16,17)), 108, TOUT),
    ]
    print(f"[19j] Running 8 universal-obstruction & r=9-backward probes (4 threads, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg in ex.map(run_job, jobs):
            print(msg, flush=True)
    print(f"\n[19j] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
