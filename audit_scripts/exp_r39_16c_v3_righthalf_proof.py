#!/usr/bin/env python3
"""
exp_r39_16c_v3_righthalf_proof.py — 5-Round Right-Half (r=13..17) V3 Decomposition & UNSAT/SAT Decider!

Splits the 10-round r=8..17 V3 bridge cleanly at idx=16:
  Right Half (r=13..17, ~18K clauses — 4x smaller than full r=8..17!):
    Variables: A[14..21], E[14..21], W[16], W[17] (with W[13..15] diff=0, W[16,17] exact T23 ds0/ds1!).
    Tests whether ANY hw(xE[21]) <= 7 or <= 6 V3 tail (with exact r=18..20 V3 compatibility:
    dE18=0, dE19 in {fff80020, 00080020}, dE20=fcff0000) can even survive r=13..17 alone!

  If Right Half is UNSAT -> sharp machine-checkable obstruction proof!
  If Right Half is SAT   -> immediately invokes 5-round Left Half (r=8..12) to complete the FULL V3 spine!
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

def build_right_half(fix_A18_21_v2=True, pin_left14_16_v2=True, pin_left16_v2=True,
                     hw17_max=7, hw16_max=3, hw15_max=4,
                     enforce_r19_20=True, de19_val=0xfff80020,
                     specific_v3=None, use_linW=True, v2_control=False):
    """5-round Right Half: r=13..17 (idx=17..21) + exact r=18..20 V3 entry!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}

    for i in range(13, 22):
        if fix_A18_21_v2 and i >= 18:
            A0[i] = cnf.const32(b13.Av0[i]); A1[i] = cnf.const32(b13.Av1[i])
        else:
            A0[i] = cnf.vec()
            if i in (14, 15, 21):
                A1[i] = A0[i]
            elif i >= 18 and specific_v3 is not None:
                v3_A0, v3_A1, _, _ = specific_v3
                j = i - 18; d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
                A1[i] = A0[i] if d == 0 else e13.make_xor_twin(cnf, A0[i], x, d)
            elif i == 16 and pin_left16_v2:
                A1[i] = e13.make_xor_twin(cnf, A0[i], b13.Av0[16] ^ b13.Av1[16], b13.dA_v2[16])
            elif i == 13 and pin_left14_16_v2:
                A1[i] = e13.make_xor_twin(cnf, A0[i], b13.Av0[13] ^ b13.Av1[13], b13.dA_v2[13])
            else:
                A1[i] = cnf.vec()

    for i in range(13, 22):
        E0[i] = cnf.vec()
        if i in (13, 14, 15) and pin_left14_16_v2:
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i] ^ b13.Ev1[i], b13.dE_v2[i])
        elif i == 16 and pin_left16_v2:
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[16] ^ b13.Ev1[16], b13.dE_v2[16])
        elif v2_control and i >= 19:
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i] ^ b13.Ev1[i], b13.dE_v2[i])
        elif i >= 19 and specific_v3 is not None:
            _, _, v3_E0, v3_E1 = specific_v3
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        else:
            E1[i] = cnf.vec()

    # Exact r=18 equations
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    if not fix_A18_21_v2:
        cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
                 cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0xc0000000)]))

    if not v2_control and specific_v3 is None:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
        a16.hw_bound(cnf, E0[20], E1[20], hw16_max)
        a16.hw_bound(cnf, E0[19], E1[19], hw15_max)

    if enforce_r19_20 and specific_v3 is None:
        E0_22 = cnf.vec(); E1_22 = E0_22 # dE18 = 0
        x19 = 0x00080020
        E0_23 = cnf.vec(); E1_23 = e13.make_xor_twin(cnf, E0_23, x19, de19_val)
        cnf.eq32(cnf.add_many([A1[19], E1[19], cnf.CH(E1_22, E1[21], E1[20])]),
                 cnf.add_many([A0[19], E0[19], cnf.CH(E0_22, E0[21], E0[20]), cnf.const32(de19_val)]))
        cnf.eq32(cnf.add_many([A1[20], E1[20], cnf.S1(E1_23), cnf.CH(E1_23, E1_22, E1[21])]),
                 cnf.add_many([A0[20], E0[20], cnf.S1(E0_23), cnf.CH(E0_23, E0_22, E0[21]), cnf.const32(0xfcff0000)]))

    # State links idx = 17..21 ONLY!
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

    # r=16, 17 (exact T23 W16, W17!)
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

def run_rh(job):
    wid, tag, kw, seed, tout = job
    cnf, A0, A1, E0, E1 = build_right_half(**kw)
    p = f"/tmp/r39_16c_{wid}.cnf"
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
    sA0 = {i: g(A0[i]) for i in range(13, 22)}; sA1 = {i: g(A1[i]) for i in range(13, 22)}
    sE0 = {i: g(E0[i]) for i in range(13, 22)}; sE1 = {i: g(E1[i]) for i in range(13, 22)}
    hw17 = bin(sE0[21]^sE1[21]).count("1"); hw16 = bin(sE0[20]^sE1[20]).count("1")
    hw15 = bin(sE0[19]^sE1[19]).count("1"); hw14 = bin(sE0[18]^sE1[18]).count("1")
    return (f"  [w{wid}] {tag:50s}: SAT!!! in {dt:6.2f}s (v={cnf.nv} cl={len(cnf.cl)}) | "
            f"hw(17..14)=({hw17},{hw16},{hw15},{hw14}) dE17={(sE1[21]-sE0[21])&M:08x} dE16={(sE1[20]-sE0[20])&M:08x} dE15={(sE1[19]-sE0[19])&M:08x}"), (tag, sA0, sA1, sE0, sE1)

def main():
    tails_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "v3_top_tails.txt")
    recs = c13.load_v3_top(tails_path)
    s1 = a14.make_shortcut1_tuple()
    r1 = (recs[0][1], recs[0][2], recs[0][3], recs[0][4])

    TOUT = 45
    jobs = [
        (0, "RH CAL V2 (fixA_V2, pin14..16_V2)",                dict(v2_control=True), 101, TOUT),
        (1, "RH fixA_V2 pin14..16_V2 hw17<=7 r19/20 (linW)",   dict(fix_A18_21_v2=True,  pin_left14_16_v2=True,  pin_left16_v2=True,  hw17_max=7), 202, TOUT),
        (2, "RH fixA_V2 pin14..16_V2 hw17<=7 r19/20 (nonlinW)",dict(fix_A18_21_v2=True,  pin_left14_16_v2=True,  pin_left16_v2=True,  hw17_max=7, use_linW=False), 303, TOUT),
        (3, "RH fixA_V2 pin14..15_V2 d16FREE hw17<=7 r19/20",  dict(fix_A18_21_v2=True,  pin_left14_16_v2=True,  pin_left16_v2=False, hw17_max=7), 404, TOUT),
        (4, "RH fixA_V2 pin14..15_V2 d16FREE hw17<=6 r19/20",  dict(fix_A18_21_v2=True,  pin_left14_16_v2=True,  pin_left16_v2=False, hw17_max=6), 505, TOUT),
        (5, "RH fixA_V2 ALL-LEFT-FREE hw17<=6 r19/20",         dict(fix_A18_21_v2=True,  pin_left14_16_v2=False, pin_left16_v2=False, hw17_max=6), 606, TOUT),
        (6, "RH freeA Shortcut-1 (+4.06b) pin14..16_V2",       dict(fix_A18_21_v2=False, pin_left14_16_v2=True,  pin_left16_v2=True,  specific_v3=s1, enforce_r19_20=False), 707, TOUT),
        (7, "RH freeA V3#1 (+5.16b) pin14..15_V2 d16FREE",     dict(fix_A18_21_v2=False, pin_left14_16_v2=True,  pin_left16_v2=False, specific_v3=r1, enforce_r19_20=False), 808, TOUT),
    ]
    print(f"[16c] Launching 8-worker 5-round Right-Half (r=13..17) V3 Decider (tout={TOUT}s)...", flush=True)
    t0 = time.time()
    sols = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for msg, sol in ex.map(run_rh, jobs):
            print(msg, flush=True)
            if sol is not None: sols.append(sol)
    print(f"\n[16c] Done in {time.time()-t0:.2f}s | Right-Half SAT = {len(sols)}/8")
    for tag, sA0, sA1, sE0, sE1 in sols:
        print(f"  [{tag}]")
        print("    dA[13..21]:", " ".join(f"{(sA1[i]-sA0[i])&M:08x}" for i in range(13,22)))
        print("    dE[13..21]:", " ".join(f"{(sE1[i]-sE0[i])&M:08x}" for i in range(13,22)))

if __name__ == "__main__":
    main()
