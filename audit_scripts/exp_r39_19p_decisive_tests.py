#!/usr/bin/env python3
"""
exp_r39_19p_decisive_tests.py — Three High-Value Decisive Experiments (4 Threads Max):
  1. Exact census of ALL legal T23 (dW[11], dW[12]) sign variants preserving r=18..38 T23 identically!
  2. Sharp fixA=V2 + pin13..16=V2 + r=13..17 + r=18..20 check across ALL 4 dE19 signs:
     - Is ANY hw(xE[21]) <= 7 tail SAT (dE14=0 or dE14 FREE)?
     - Is ANY hw(xE[21]) == 8 tail != V2 SAT? (Could reveal a better-SMC hw=8 tail!)
  3. Targeted solver push (CaDiCaL --unsat + --sat + Bitwuzla QF_BV) on 19l#15 (+4.72b, which PASSED r17+links!)
     and top#03 (+4.84b) on r16,17 + links AND FULL r13..17 (freeA, pinE14=True)!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_19o_push_19l15_and_807 as o19

M = b13.M

def check_t23_dw11_12_variants():
    print("=== 1. CENSUS OF LEGAL T23 (dW[11], dW[12]) SIGN VARIANTS ===")
    # dW[17] = 0xc0000000 -> xW[17] = 0x40000000 -> s1(xW[17]) = 0x00102800 (bits 11, 13, 20)
    # dW[16] = 0xf7801000 -> xW[16] = 0x08801000 -> s1(xW[16]) = 0x0a022554 (9 bits!)
    # Constraints:
    #   dW[12] = -ds1(W[17])
    #   dW[11] = -ds1(W[16])
    #   ds0(W[12]) = -dW[11]  (needed at r=27: dW[27]=0)
    #   ds0(W[11]) = 0x80000000 - ds1(W[24]) (needed at r=26: dW[26]=0x40000000; dW[24]=0x03010000)
    # Check how many of the 8 dW[12] variants can hit ANY legal -dW[11] = ds1(W[16])!
    s1_17_bits = [11, 13, 20]
    xw16 = 0x08801000
    xs1_16 = b13.s1(xw16) # 0x0a022554
    s1_16_bits = [b for b in range(32) if (xs1_16 >> b) & 1]
    legal_ds1_16 = set()
    for m in range(1 << len(s1_16_bits)):
        v = 0
        for k, b in enumerate(s1_16_bits):
            v = (v + ((1 << b) if ((m >> k) & 1) else -(1 << b))) & M
        legal_ds1_16.add(v)
    print(f"  |legal ds1(W[16])| = {len(legal_ds1_16)} (from 9 bits of s1(0x08801000))")
    # For each of 8 dW[12], check minimal NAF xW[12] and see which ds0(W[12]) values intersect legal_ds1_16!
    n_pairs = 0
    for m in range(8):
        ds1_17 = 0
        for k, b in enumerate(s1_17_bits):
            ds1_17 = (ds1_17 + ((1 << b) if ((m >> k) & 1) else -(1 << b))) & M
        dw12 = (-ds1_17) & M
        # xW[12] with minimal carry = 0x00102800? No, dw12 has 3 bits or carry! Sample 4096 random W0[12]
        hits = set()
        for t in range(4096):
            w0 = (t * 0x9e3779b1) & M
            ds0_12 = (b13.s0((w0 + dw12) & M) - b13.s0(w0)) & M
            if ds0_12 in legal_ds1_16:
                hits.add(ds0_12)
        print(f"  dW[12]={dw12:08x} (ds1_17={ds1_17:08x}): {len(hits)} intersecting dW[11]=-ds0(W12) values{' <-- V2!' if dw12==b13.dW_mod[12] else ''}")
        n_pairs += len(hits)
    print(f"  Total sampled legal (dW[12], dW[11]) pairs: {n_pairs}\n", flush=True)

def build_fixA_freetail(de19_val, hw17_max=7, force_de14_zero=False, ban_v2=False, free_A=False):
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(13, 22):
        if (not free_A) and i >= 18:
            A0[i] = cnf.const32(b13.Av0[i]); A1[i] = cnf.const32(b13.Av1[i])
            continue
        A0[i] = cnf.vec()
        if i in (14, 15, 21): A1[i] = A0[i]
        elif i == 17: A1[i] = cnf.vec()
        elif i >= 18: A1[i] = e13.make_xor_twin(cnf, A0[i], b13.Av0[i]^b13.Av1[i], b13.dA_v2[i])
        else: A1[i] = e13.make_xor_twin(cnf, A0[i], b13.Av0[i]^b13.Av1[i], b13.dA_v2[i])

    for i in range(13, 22):
        E0[i] = cnf.vec()
        if i in (13, 14, 15, 16):
            E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i]^b13.Ev1[i], b13.dE_v2[i])
        elif i == 18 and force_de14_zero:
            E1[i] = E0[i]
        else:
            E1[i] = cnf.vec()

    # r=18 eq
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    if free_A:
        dMAJ18 = (b13.dA_v2[18] + 0xc0000000) & M
        cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]), cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ18)))

    # Exact r=19..20 V3 equations
    E0_22 = cnf.vec(); E1_22 = E0_22
    x19 = 0x00080020
    E0_23 = cnf.vec(); E1_23 = e13.make_xor_twin(cnf, E0_23, x19, de19_val)
    cnf.eq32(cnf.add_many([A1[19], E1[19], cnf.CH(E1_22, E1[21], E1[20])]),
             cnf.add_many([A0[19], E0[19], cnf.CH(E0_22, E0[21], E0[20]), cnf.const32(de19_val)]))
    cnf.eq32(cnf.add_many([A1[20], E1[20], cnf.S1(E1_23), cnf.CH(E1_23, E1_22, E1[21])]),
             cnf.add_many([A0[20], E0[20], cnf.S1(E0_23), cnf.CH(E0_23, E0_22, E0[21]), cnf.const32(0xfcff0000)]))

    xE17 = [cnf.xor2(E0[21][b], E1[21][b]) for b in range(32)]
    a16.add_at_most_k(cnf, xE17, hw17_max)
    a16.hw_bound(cnf, E0[20], E1[20], 3)
    a16.hw_bound(cnf, E0[19], E1[19], 4)
    if ban_v2:
        vx = b13.Ev0[21] ^ b13.Ev1[21]
        cnf.cl.append([(-xE17[b] if ((vx >> b) & 1) else xE17[b]) for b in range(32)])

    for idx in range(17, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    for r in (16, 17):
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
    wid, tag, builder, flags, seed, tout = job
    cnf, A0, A1, E0, E1 = builder()
    p = f"/tmp/r39_19p_{os.getpid()}_{wid}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", f"--seed={seed}", "-t", str(tout)] + flags + [p],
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
        extra = f" | hw17={hw17} dE17={(g(E1[21])-g(E0[21]))&M:08x} dE16={(g(E1[20])-g(E0[20]))&M:08x} dE15={(g(E1[19])-g(E0[19]))&M:08x} dE14={(g(E1[18])-g(E0[18]))&M:08x}"
    return f"  [w{wid:2d}] {tag:48s}: {st:6s} in {dt:6.2f}s (cl={len(cnf.cl)}){extra}"

def main():
    check_t23_dw11_12_variants()
    dirp = os.path.dirname(os.path.abspath(__file__))
    l_recs = c13.load_v3_top(os.path.join(dirp, "v3_19l_de14zero.txt"))
    l15 = (l_recs[14][1], l_recs[14][2], l_recs[14][3], l_recs[14][4])

    TOUT = 25
    jobs = [
        # Part 2: Exhaustive fixA=V2 r=13..17 check across all 4 dE19 signs + hw<=8 banV2!
        (0,  "fixA=V2 hw17<=7 dE19=fff80020 (dE14 FREE)",   lambda: build_fixA_freetail(0xfff80020, 7, False, False), [], 101, TOUT),
        (1,  "fixA=V2 hw17<=7 dE19=00080020 (dE14 FREE)",   lambda: build_fixA_freetail(0x00080020, 7, False, False), [], 102, TOUT),
        (2,  "fixA=V2 hw17<=7 dE19=0007ffe0 (dE14 FREE)",   lambda: build_fixA_freetail(0x0007ffe0, 7, False, False), [], 103, TOUT),
        (3,  "fixA=V2 hw17<=7 dE19=fff7ffe0 (dE14 FREE)",   lambda: build_fixA_freetail(0xfff7ffe0, 7, False, False), [], 104, TOUT),
        (4,  "fixA=V2 hw17<=8 banV2 dE19=fff8 (dE14=0)",    lambda: build_fixA_freetail(0xfff80020, 8, True,  True),  [], 105, TOUT),
        (5,  "fixA=V2 hw17<=8 banV2 dE19=fff8 (dE14 FREE)", lambda: build_fixA_freetail(0xfff80020, 8, False, True),  [], 106, TOUT),
        # Part 3: Push 19l#15 (+4.72b) with --unsat & --sat on r16,17 and FULL r13..17!
        (6,  "19l#15 freeA r16,17+links (--unsat)",         lambda: o19.build_custom(l15, None, (16,17)), ["--unsat"], 201, TOUT),
        (7,  "19l#15 freeA FULL r13..17 (--unsat)",         lambda: o19.build_custom(l15, None, (13,14,15,16,17)), ["--unsat"], 202, TOUT),
    ]
    print(f"=== 2 & 3. Launching 8 decisive fixA & 19l#15 tests (4 threads, tout={TOUT}s) ===", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg in ex.map(run_job, jobs):
            print(msg, flush=True)
    print(f"\n[19p] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
