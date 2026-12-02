#!/usr/bin/env python3
"""
exp_r39_19c_xray_unsat.py — Surgical X-Ray of the 16d Right-Half (r=13..17) UNSAT Obstruction!
Tests:
  1. Single-constraint ablations on V3#1 (+5.16b) and S1-hw7 (+4.06b) to identify the EXACT
     subset of pinned left-half words (A13, A14, A15, A16, E13, E14, E15, E16) that causes UNSAT!
  2. ALL-V3-AT-ONCE Right-Half test with FREE A[18..21] + pin14..16_V2 (hw17<=7 and hw17<=6)
     to see if ANY hw17<=7 tail at all can connect to V2's exact r=9..12 frontier!
  3. Quick check of V3#3, V3#4, V3#7, V3#8 (lowest hw_e14=4..5!) on RH pin14..16_V2.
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

def build_rh_ablation(specific_v3=None, pin_A=set(), pin_E=set(),
                      hw17_max=7, enforce_r19_20=False, de19_val=0xfff80020,
                      use_linW=True, pin_x_mode=True, drop_r13=False, drop_r14=False):
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(13, 22):
        A0[i] = cnf.vec()
        if i == 21:
            A1[i] = A0[i]
        elif i >= 18 and specific_v3 is not None:
            v3_A0, v3_A1, _, _ = specific_v3
            j = i - 18; d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            A1[i] = A0[i] if d == 0 else e13.make_xor_twin(cnf, A0[i], x, d)
        elif i in pin_A:
            d = b13.dA_v2[i]; x = b13.Av0[i] ^ b13.Av1[i]
            if d == 0: A1[i] = A0[i]
            elif pin_x_mode: A1[i] = e13.make_xor_twin(cnf, A0[i], x, d)
            else: A1[i] = cnf.add2(A0[i], cnf.const32(d))
        else:
            A1[i] = cnf.vec()

    for i in range(13, 22):
        E0[i] = cnf.vec()
        if i >= 19 and specific_v3 is not None:
            _, _, v3_E0, v3_E1 = specific_v3
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        elif i in pin_E:
            d = b13.dE_v2[i]; x = b13.Ev0[i] ^ b13.Ev1[i]
            if d == 0: E1[i] = E0[i]
            elif pin_x_mode: E1[i] = e13.make_xor_twin(cnf, E0[i], x, d)
            else: E1[i] = cnf.add2(E0[i], cnf.const32(d))
        else:
            E1[i] = cnf.vec()

    # Exact r=18 eqs
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
             cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0xc0000000)]))

    if specific_v3 is None:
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

    for idx in range(17, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    for r in (13, 14, 15):
        if r == 13 and drop_r13: continue
        if r == 14 and drop_r14: continue
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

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

def run_job(job):
    wid, tag, builder, seed, tout = job
    cnf, A0, A1, E0, E1 = builder()
    p = f"/tmp/r39_19c_{os.getpid()}_{wid}.cnf"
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
        hw17 = bin(g(E0[21]) ^ g(E1[21])).count("1")
        extra = f" | hw17={hw17} dE17={(g(E1[21])-g(E0[21]))&M:08x} dE16={(g(E1[20])-g(E0[20]))&M:08x} dE15={(g(E1[19])-g(E0[19]))&M:08x} dE14={(g(E1[18])-g(E0[18]))&M:08x}"
    return f"  [w{wid:2d}] {tag:48s}: {st:6s} in {dt:6.2f}s (cl={len(cnf.cl)}){extra}"

def main():
    tails_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "v3_top_tails.txt")
    recs = c13.load_v3_top(tails_path)
    s1 = a14.make_shortcut1_tuple()
    r1 = (recs[0][1], recs[0][2], recs[0][3], recs[0][4])
    r7 = (recs[6][1], recs[6][2], recs[6][3], recs[6][4])
    r8 = (recs[7][1], recs[7][2], recs[7][3], recs[7][4])

    ALL_A = {13, 14, 15, 16}
    ALL_E = {13, 14, 15, 16}
    TOUT = 15
    jobs = [
        # X-ray V3#1 UNSAT core:
        (0,  "V3#1 baseline pin ALL A/E[13..16] (16d)",      lambda: build_rh_ablation(r1, ALL_A, ALL_E), 101, TOUT),
        (1,  "V3#1 drop r=13 eq (keep r=14..18 only!)",     lambda: build_rh_ablation(r1, ALL_A, ALL_E, drop_r13=True), 102, TOUT),
        (2,  "V3#1 drop r=13,14 (keep r=15..18 only!)",     lambda: build_rh_ablation(r1, ALL_A, ALL_E, drop_r13=True, drop_r14=True), 103, TOUT),
        (3,  "V3#1 pin ALL mod-only (pin_x_mode=False!)",   lambda: build_rh_ablation(r1, ALL_A, ALL_E, pin_x_mode=False), 104, TOUT),
        (4,  "V3#1 drop E16 pin only (pin A13..16,E13..15)",lambda: build_rh_ablation(r1, ALL_A, {13,14,15}), 105, TOUT),
        (5,  "V3#1 drop A16 pin only (pin A13..15,E13..16)",lambda: build_rh_ablation(r1, {13,14,15}, ALL_E), 106, TOUT),
        (6,  "V3#1 drop E15 pin only (pin A13..16,E13,14,16)",lambda: build_rh_ablation(r1, ALL_A, {13,14,16}), 107, TOUT),
        (7,  "S1-hw7 drop r=13,14 (keep r=15..18 only!)",   lambda: build_rh_ablation(s1, ALL_A, ALL_E, drop_r13=True, drop_r14=True), 108, TOUT),
        (8,  "S1-hw7 pin ALL mod-only (pin_x_mode=False!)", lambda: build_rh_ablation(s1, ALL_A, ALL_E, pin_x_mode=False), 109, TOUT),
        (9,  "V3#7 (hw14=4!) pin ALL A/E[13..16]",          lambda: build_rh_ablation(r7, ALL_A, ALL_E), 110, TOUT),
        (10, "V3#8 (hw14=4!) pin ALL A/E[13..16]",          lambda: build_rh_ablation(r8, ALL_A, ALL_E), 111, TOUT),
        (11, "ALL-V3 freeA hw17<=7 r19/20 pin ALL A/E13..16",lambda: build_rh_ablation(None, ALL_A, ALL_E, hw17_max=7, enforce_r19_20=True), 112, TOUT),
    ]
    print(f"[19c] Running 12 X-ray UNSAT ablations (4 threads, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg in ex.map(run_job, jobs):
            print(msg, flush=True)
    print(f"\n[19c] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
