#!/usr/bin/env python3
"""
exp_r39_19r_final_push.py — Final 4-Thread Breakthrough & Sharp-Boundary Push!
Combines our sharpest remaining shots:
  1. r=12..17 (fixA=V2, A[12..15],E[12..15]=V2, d16 FREE connected by exact W12!) on:
     - CAL V2 (calibration!)
     - fixA#02 (+4.98b, hw17=6, dE17=0x807be401, pinE14=True!)
     - fixA#03 (+4.95b, hw17=6, dE17=0x807c23ff, pinE14=True!)
  2. 19l#15 (+4.72b, hw17=7, hw14=3, PASSED r17+links SAT!) on:
     - r16,17 + links17..21 with Bitwuzla QF_BV (word-level SMT!) AND CaDiCaL --sat (55s)
     - FULL r=13..17 with CaDiCaL (55s)
  3. Sharp UNSAT/SAT decision (55s --unsat) on the remaining top 0x807... tails on V2's A[13..16]:
     - top#03 (+4.84b) r17+links (freeA, pinE14=True)
     - fixA#02 (+4.98b) r17+links (freeA, pinE14=True)
"""
import sys, os, time, hashlib, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_19o_push_19l15_and_807 as o19

M = b13.M

def build_r12_17_fixA_d16free(v3_tuple, pin_e14=True):
    """6-round r=12..17 with A[18..21]=V2 FIXED, A[12..15],E[12..15]=V2, d[16],d[17] FREE (exact W12,W16,W17)!"""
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
        else: A1[i] = cnf.vec() # 16, 17 FREE!

    for i in range(12, 22):
        E0[i] = cnf.vec()
        if i == 12: E1[i] = e13.make_xor_twin(cnf, E0[i], 0x40000000, 0x40000000)
        elif i in (13, 14, 15): E1[i] = e13.make_xor_twin(cnf, E0[i], b13.Ev0[i]^b13.Ev1[i], b13.dE_v2[i])
        elif i >= 19 or (pin_e14 and i == 18):
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else e13.make_xor_twin(cnf, E0[i], x, d)
        else:
            E1[i] = cnf.vec() # 16, 17 (and 18 if not pin_e14) FREE!

    # r=18 eq
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))

    for idx in range(16, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    for r in (12, 16, 17):
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
        w0 = cnf.vec(); w1 = e13.make_xor_twin(cnf, w0, xw, b13.dW_mod[r])
        for b in range(32):
            if (s0m >> b) & 1: e13.add_lin_s0_bit(cnf, w0, b, (s0v >> b) & 1)
            if (s1m >> b) & 1: e13.add_lin_s1_bit(cnf, w0, b, (s1v >> b) & 1)
        for A, E, W in ((A0, E0, w0), (A1, E1, w1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W]))

    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)
    return cnf, A0, A1, E0, E1

def solve_bitwuzla_rh(v3_tuple, rounds_E=(16,17), tout=50):
    """Word-level QF_BV Bitwuzla on right half (r=16,17 or r=13..17) with V2 A[13..16],E[13..16] & pinE14=True!"""
    v3_A0, v3_A1, v3_E0, v3_E1 = v3_tuple
    lines = ["(set-logic QF_BV)"]
    def bv(x): return f"#x{x & M:08x}"
    def rotr(x, n): return f"((_ rotate_right {n}) {x})"
    def shr(x, n): return f"(bvlshr {x} {bv(n)})"
    def S0s(x): return f"(bvxor (bvxor {rotr(x,2)} {rotr(x,13)}) {rotr(x,22)})"
    def S1s(x): return f"(bvxor (bvxor {rotr(x,6)} {rotr(x,11)}) {rotr(x,25)})"
    def s0s(x): return f"(bvxor (bvxor {rotr(x,7)} {rotr(x,18)}) {shr(x,3)})"
    def s1s(x): return f"(bvxor (bvxor {rotr(x,17)} {rotr(x,19)}) {shr(x,10)})"
    def CHs(e,f,g): return f"(bvxor (bvand {e} {f}) (bvand (bvnot {e}) {g}))"
    def MJs(a,b,c): return f"(bvxor (bvxor (bvand {a} {b}) (bvand {a} {c})) (bvand {b} {c}))"
    def add(*xs):
        acc = xs[0]
        for y in xs[1:]: acc = f"(bvadd {acc} {y})"
        return acc

    for i in range(13, 22):
        lines.append(f"(declare-const A0_{i} (_ BitVec 32))")
        lines.append(f"(declare-const E0_{i} (_ BitVec 32))")
    A1, E1 = {}, {}
    for i in range(13, 22):
        if i in (14, 15, 21): A1[i] = f"A0_{i}"
        elif i == 17:
            lines.append("(declare-const A1_17 (_ BitVec 32))"); A1[i] = "A1_17"
        elif i >= 18:
            j = i - 18; d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            if d == 0: A1[i] = f"A0_{i}"
            else:
                rm, rv = e13.solve_xor_to_mod(x, d)
                lines.append(f"(assert (= (bvand A0_{i} {bv(rm)}) {bv(rv)}))")
                A1[i] = f"(bvxor A0_{i} {bv(x)})"
        else:
            d = b13.dA_v2[i]; x = b13.Av0[i] ^ b13.Av1[i]
            rm, rv = e13.solve_xor_to_mod(x, d)
            lines.append(f"(assert (= (bvand A0_{i} {bv(rm)}) {bv(rv)}))")
            A1[i] = f"(bvxor A0_{i} {bv(x)})"
    for i in range(13, 22):
        if i == 17:
            lines.append("(declare-const E1_17 (_ BitVec 32))"); E1[i] = "E1_17"
        elif i >= 18:
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            if d == 0: E1[i] = f"E0_{i}"
            else:
                rm, rv = e13.solve_xor_to_mod(x, d)
                lines.append(f"(assert (= (bvand E0_{i} {bv(rm)}) {bv(rv)}))")
                E1[i] = f"(bvxor E0_{i} {bv(x)})"
        else:
            d = b13.dE_v2[i]; x = b13.Ev0[i] ^ b13.Ev1[i]
            rm, rv = e13.solve_xor_to_mod(x, d)
            lines.append(f"(assert (= (bvand E0_{i} {bv(rm)}) {bv(rv)}))")
            E1[i] = f"(bvxor E0_{i} {bv(x)})"

    # r=18 eqs
    lines.append(f"(assert (= {add(A1[18], E1[18], S1s(E1[21]), CHs(E1[21], E1[20], E1[19]))} "
                 f"{add('A0_18', 'E0_18', S1s('E0_21'), CHs('E0_21', 'E0_20', 'E0_19'))}))")
    dMAJ18 = (((v3_A1[0] - v3_A0[0]) & M) + 0xc0000000) & M
    lines.append(f"(assert (= {MJs(A1[21], A1[20], A1[19])} {add(MJs('A0_21', 'A0_20', 'A0_19'), bv(dMAJ18))}))")

    for idx in range(17, 22):
        lines.append(f"(assert (= {add(f'E0_{idx}', S0s(f'A0_{idx-1}'), MJs(f'A0_{idx-1}', f'A0_{idx-2}', f'A0_{idx-3}'))} {add(f'A0_{idx-4}', f'A0_{idx}')}))")
        lines.append(f"(assert (= {add(E1[idx], S0s(A1[idx-1]), MJs(A1[idx-1], A1[idx-2], A1[idx-3]))} {add(A1[idx-4], A1[idx])}))")

    for r in (13, 14, 15):
        if r not in rounds_E: continue
        idx = r + 4
        lines.append(f"(assert (= {add(E1[idx], f'A0_{idx-4}', f'E0_{idx-4}', S1s(f'E0_{idx-1}'), CHs(f'E0_{idx-1}',f'E0_{idx-2}',f'E0_{idx-3}'))} "
                     f"{add(f'E0_{idx}', A1[idx-4], E1[idx-4], S1s(E1[idx-1]), CHs(E1[idx-1],E1[idx-2],E1[idx-3]))}))")

    for r in (16, 17):
        if r not in rounds_E: continue
        idx = r + 4
        lines.append(f"(declare-const W0_{r} (_ BitVec 32))")
        xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
        lines.append(f"(assert (= (bvand W0_{r} {bv(wm)}) {bv(wv)}))")
        w1 = f"(bvxor W0_{r} {bv(xw)})"
        lines.append(f"(assert (= (bvand {s0s(f'W0_{r}')} {bv(s0m)}) {bv(s0v)}))")
        lines.append(f"(assert (= (bvand {s1s(f'W0_{r}')} {bv(s1m)}) {bv(s1v)}))")
        lines.append(f"(assert (= E0_{idx} {add(f'A0_{idx-4}', f'E0_{idx-4}', S1s(f'E0_{idx-1}'), CHs(f'E0_{idx-1}',f'E0_{idx-2}',f'E0_{idx-3}'), bv(b13.K[r]), f'W0_{r}')}))")
        lines.append(f"(assert (= {E1[idx]} {add(A1[idx-4], E1[idx-4], S1s(E1[idx-1]), CHs(E1[idx-1],E1[idx-2],E1[idx-3]), bv(b13.K[r]), w1)}))")

    lines.append("(check-sat)")
    p = f"/tmp/r39_19r_bw_{os.getpid()}_{time.time_ns()}.smt2"
    with open(p, "w") as f: f.write("\n".join(lines) + "\n")
    t0 = time.time()
    try:
        res = subprocess.run(["/opt/homebrew/bin/bitwuzla", "-t", str(tout*1000), p],
                             capture_output=True, text=True, timeout=tout+5)
        out = res.stdout.strip().splitlines()
        st = out[0].upper() if out else f"ERR({res.returncode})"
    except subprocess.TimeoutExpired:
        st = "TO"
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    return st, dt

def run_job(job):
    wid, tag, kind, arg, tout = job
    if kind == "bitwuzla":
        st, dt = solve_bitwuzla_rh(arg["v3"], arg["rounds_E"], tout)
        return f"  [w{wid}] {tag:48s}: {st:6s} in {dt:6.2f}s [Bitwuzla QF_BV]"
    cnf, A0, A1, E0, E1 = arg["builder"]()
    p = f"/tmp/r39_19r_{os.getpid()}_{wid}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", f"--seed={arg['seed']}", "-t", str(tout)] + arg["flags"] + [p],
                         capture_output=True, text=True)
    dt = time.time() - t0
    st = {10: "SAT", 20: "UNSAT"}.get(res.returncode, f"TO({res.returncode})")
    extra = ""
    if st == "UNSAT" and arg.get("save"):
        h16 = hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]
        dst = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sat_artifacts", arg["save"])
        os.replace(p, dst)
        extra = f" [SAVED {arg['save']} sha={h16}]"
    else:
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
            extra = f" | dA16={(g(A1[16])-g(A0[16]))&M:08x} dE16={(g(E1[16])-g(E0[16]))&M:08x} dE17={(g(E1[21])-g(E0[21]))&M:08x}"
        try: os.remove(p)
        except OSError: pass
    return f"  [w{wid}] {tag:48s}: {st:6s} in {dt:6.2f}s (cl={len(cnf.cl)}){extra}"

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
    l15 = (l_recs[14][1], l_recs[14][2], l_recs[14][3], l_recs[14][4])

    TOUT = 45
    jobs = [
        (0, "CAL V2  r12..17 fixA=V2 d16FREE (pinE14=0)",   "cadical", dict(builder=lambda: build_r12_17_fixA_d16free(v2_t, True), seed=101, flags=[]), TOUT),
        (1, "fixA#02 (+4.98b) r12..17 fixA=V2 d16FREE",     "cadical", dict(builder=lambda: build_r12_17_fixA_d16free(fa2,  True), seed=102, flags=[]), TOUT),
        (2, "fixA#03 (+4.95b) r12..17 fixA=V2 d16FREE",     "cadical", dict(builder=lambda: build_r12_17_fixA_d16free(fa3,  True), seed=103, flags=[]), TOUT),
        (3, "19l#15 (+4.72b) freeA r16,17+links (Bitwuzla)","bitwuzla", dict(v3=l15, rounds_E=(16,17)), TOUT),
        (4, "19l#15 (+4.72b) freeA FULL r13..17 (Bitwuzla)","bitwuzla", dict(v3=l15, rounds_E=(13,14,15,16,17)), TOUT),
        (5, "19l#15 (+4.72b) freeA r16,17+links (--sat)",   "cadical", dict(builder=lambda: o19.build_custom(l15, None, (16,17)), seed=201, flags=["--sat"]), TOUT),
        (6, "top#03 (+4.84b) freeA r17+links (--unsat)",    "cadical", dict(builder=lambda: o19.build_custom(t3,  None, (17,)), seed=202, flags=["--unsat"], save="c104_top3_r17_unsat.cnf"), TOUT),
        (7, "fixA#02 (+4.98b) freeA r17+links (--unsat)",   "cadical", dict(builder=lambda: o19.build_custom(fa2, None, (17,)), seed=203, flags=["--unsat"], save="c104_fixA2_r17_unsat.cnf"), TOUT),
    ]
    print(f"[19r] Launching 8 final-push jobs (4 threads, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg in ex.map(run_job, jobs):
            print(msg, flush=True)
    print(f"\n[19r] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
