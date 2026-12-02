#!/usr/bin/env python3
"""exp_r39_25d_bitwuzla_bv.py — Native Word-Level SMT-LIB2 Bitwuzla Solver for R=39 r=8..18!

Encodes 100% CONCRETE AE_14..21 + r=8..18 (+ optional W[11,12,16,17] linear constraints)
as native (_ BitVec 32) SMT-LIB2 for Bitwuzla (word-level rewriting + AIG bitblasting + Kissat/CaDiCaL!).
Supports pin(A13, E13..15), free(A16, E16, A17, E17) on BOTH b=31 AND V3 (b=30)!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor, as_completed

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_24g_v3_concrete_killshot as g24
import exp_r39_24d_b31_concrete_killshot as d24

M = 0xffffffff
K = b13.K
s0, s1 = h20.s0, h20.s1

def bv32(v): return f"#x{v & M:08x}"

def emit_signed_pin(lines, v0, v1, xmask, dmod):
    if xmask == 0 and dmod == 0:
        lines.append(f"(assert (= {v1} {v0}))")
        return
    rhs = (xmask - dmod) & M
    if (rhs & 1) == 0:
        wm = xmask & 0x7fffffff
        wv = (rhs >> 1) & 0x7fffffff
        if (wv & ~wm) == 0:
            if wm:
                lines.append(f"(assert (= (bvand {v0} {bv32(wm)}) {bv32(wv)}))")
            lines.append(f"(assert (= {v1} (bvxor {v0} {bv32(xmask)})))")
            return
    lines.append(f"(assert (= (bvxor {v0} {v1}) {bv32(xmask)}))")
    lines.append(f"(assert (= (bvsub {v1} {v0}) {bv32(dmod)}))")

def build_smt2(is_b31, lf, rt, pin_A13_15=True, include_W=()):
    L = [
        "(set-logic QF_BV)",
        "(define-fun ror ((x (_ BitVec 32)) (n (_ BitVec 32))) (_ BitVec 32) (bvor (bvlshr x n) (bvshl x (bvsub #x00000020 n))))",
        "(define-fun S0 ((x (_ BitVec 32))) (_ BitVec 32) (bvxor (bvxor ((_ rotate_right 2) x) ((_ rotate_right 13) x)) ((_ rotate_right 22) x)))",
        "(define-fun S1 ((x (_ BitVec 32))) (_ BitVec 32) (bvxor (bvxor ((_ rotate_right 6) x) ((_ rotate_right 11) x)) ((_ rotate_right 25) x)))",
        "(define-fun s0 ((x (_ BitVec 32))) (_ BitVec 32) (bvxor (bvxor ((_ rotate_right 7) x) ((_ rotate_right 18) x)) (bvlshr x #x00000003)))",
        "(define-fun s1 ((x (_ BitVec 32))) (_ BitVec 32) (bvxor (bvxor ((_ rotate_right 17) x) ((_ rotate_right 19) x)) (bvlshr x #x0000000a)))",
        "(define-fun CH ((x (_ BitVec 32)) (y (_ BitVec 32)) (z (_ BitVec 32))) (_ BitVec 32) (bvxor (bvand x y) (bvand (bvnot x) z)))",
        "(define-fun MJ ((x (_ BitVec 32)) (y (_ BitVec 32)) (z (_ BitVec 32))) (_ BitVec 32) (bvxor (bvxor (bvand x y) (bvand x z)) (bvand y z)))",
    ]
    for i in range(10, 22):
        L.append(f"(declare-const A0_{i} (_ BitVec 32))")
        if i in (10, 11, 14, 15, 21):
            L.append(f"(define-fun A1_{i} () (_ BitVec 32) A0_{i})")
        else:
            L.append(f"(declare-const A1_{i} (_ BitVec 32))")
    for i in range(11, 22):
        L.append(f"(declare-const E0_{i} (_ BitVec 32))")
        if i == 11 or (is_b31 and i == 18):
            L.append(f"(define-fun E1_{i} () (_ BitVec 32) E0_{i})")
        else:
            L.append(f"(declare-const E1_{i} (_ BitVec 32))")

    # r=8 bit 30 or 31
    if is_b31:
        L.append("(assert (= A1_12 (bvxor A0_12 #x80000000)))")
        L.append("(assert (= E1_12 (bvxor E0_12 #x80000000)))")
    else:
        L.append("(assert (= (bvand A0_12 #x40000000) #x00000000))")
        L.append("(assert (= A1_12 (bvxor A0_12 #x40000000)))")
        L.append("(assert (= (bvand E0_12 #x40000000) #x00000000))")
        L.append("(assert (= E1_12 (bvxor E0_12 #x40000000)))")

    if pin_A13_15:
        emit_signed_pin(L, "A0_13", "A1_13", lf["xA"][13], lf["dA"][13])
        for i in (13, 14, 15):
            emit_signed_pin(L, f"E0_{i}", f"E1_{i}", lf["xE"][i], lf["dE"][i])

    for i in (18, 19, 20):
        emit_signed_pin(L, f"A0_{i}", f"A1_{i}", rt["xA"][i], rt["dA"][i])
    for i in ((19, 20, 21) if is_b31 else (18, 19, 20, 21)):
        emit_signed_pin(L, f"E0_{i}", f"E1_{i}", rt["xE"][i], rt["dE"][i])

    # 100% CONCRETE AE_14..21!!
    for idx in range(14, 22):
        L.append(f"(assert (= (bvadd E0_{idx} (S0 A0_{idx-1}) (MJ A0_{idx-1} A0_{idx-2} A0_{idx-3})) (bvadd A0_{idx-4} A0_{idx})))")
        L.append(f"(assert (= (bvadd E1_{idx} (S0 A1_{idx-1}) (MJ A1_{idx-1} A1_{idx-2} A1_{idx-3})) (bvadd A1_{idx-4} A1_{idx})))")
    # dAE_13
    L.append("(assert (= (bvsub (bvadd E1_13 (S0 A1_12) (MJ A1_12 A1_11 A1_10)) (bvadd E0_13 (S0 A0_12) (MJ A0_12 A0_11 A0_10))) (bvsub A1_13 A0_13)))")

    dw11 = lf["dw11"] if is_b31 else b13.dW_mod[11]
    dW = ({9:h20.DW9, 10:h20.DW10, 11:dw11, 12:h20.DW12, 13:0, 14:0, 15:0, 16:h20.DW16, 17:h20.DW17}
          if is_b31 else b13.dW_mod)
    L.append(f"(assert (= (bvsub E1_13 E0_13) (bvadd (bvsub (S1 E1_12) (S1 E0_12)) {bv32(dW[9])})))")
    L.append(f"(assert (= (bvsub E1_14 E0_14) (bvadd (bvsub (S1 E1_13) (S1 E0_13)) (bvsub (CH E1_13 E1_12 E1_11) (CH E0_13 E0_12 E0_11)) {bv32(dW[10])})))")
    for r in range(11, 18):
        i = r + 4
        if r in include_W:
            L.append(f"(declare-const W0_{r} (_ BitVec 32))")
            L.append(f"(declare-const W1_{r} (_ BitVec 32))")
            L.append(f"(assert (= E0_{i} (bvadd A0_{i-4} E0_{i-4} (S1 E0_{i-1}) (CH E0_{i-1} E0_{i-2} E0_{i-3}) {bv32(K[r])} W0_{r})))")
            L.append(f"(assert (= E1_{i} (bvadd A1_{i-4} E1_{i-4} (S1 E1_{i-1}) (CH E1_{i-1} E1_{i-2} E1_{i-3}) {bv32(K[r])} W1_{r})))")
            if is_b31:
                if r == 12:
                    emit_signed_pin(L, "W0_12", "W1_12", 0x00205000, h20.DW12)
                    L.append(f"(assert (= (bvsub (s0 W1_12) (s0 W0_12)) {bv32((-dw11)&M)}))")
                elif r == 16:
                    emit_signed_pin(L, "W0_16", "W1_16", 0x11002000, h20.DW16)
                    L.append(f"(assert (= (bvsub (s0 W1_16) (s0 W0_16)) {bv32(h20.DS0_16)}))")
                    L.append(f"(assert (= (bvsub (s1 W1_16) (s1 W0_16)) {bv32((-dw11)&M)}))")
                elif r == 17:
                    L.append("(assert (= W1_17 (bvxor W0_17 #x80000000)))")
                    L.append(f"(assert (= (bvsub (s0 W1_17) (s0 W0_17)) {bv32(h20.DS0_17)}))")
                    L.append(f"(assert (= (bvsub (s1 W1_17) (s1 W0_17)) {bv32(h20.DS1_17)}))")
            else:
                xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
                emit_signed_pin(L, f"W0_{r}", f"W1_{r}", xw, b13.dW_mod[r])
                if s0m: L.append(f"(assert (= (bvand (s0 W0_{r}) {bv32(s0m)}) {bv32(s0v)}))")
                if s1m: L.append(f"(assert (= (bvand (s1 W0_{r}) {bv32(s1m)}) {bv32(s1v)}))")
        else:
            if r == 11:
                L.append(f"(assert (= (bvsub E1_{i} E0_{i}) (bvadd (bvsub (S1 E1_{i-1}) (S1 E0_{i-1})) (bvsub (CH E1_{i-1} E1_{i-2} E1_{i-3}) (CH E0_{i-1} E0_{i-2} E0_{i-3})) {bv32(dW[11])})))")
            else:
                L.append(f"(assert (= (bvsub E1_{i} E0_{i}) (bvadd (bvsub A1_{i-4} A0_{i-4}) (bvsub E1_{i-4} E0_{i-4}) (bvsub (S1 E1_{i-1}) (S1 E0_{i-1})) (bvsub (CH E1_{i-1} E1_{i-2} E1_{i-3}) (CH E0_{i-1} E0_{i-2} E0_{i-3})) {bv32(dW[r])})))")

    # r=18
    L.append("(assert (= (bvadd (bvsub A1_18 A0_18) (bvsub E1_18 E0_18) (bvsub (S1 E1_21) (S1 E0_21)) (bvsub (CH E1_21 E1_20 E1_19) (CH E0_21 E0_20 E0_19))) #x00000000))")
    dA18_exp = 0x80000000 if is_b31 else 0xc0000000
    L.append(f"(assert (= (bvsub (bvsub (MJ A1_21 A1_20 A1_19) (MJ A0_21 A0_20 A0_19)) (bvsub A1_18 A0_18)) {bv32(dA18_exp)}))")
    L.append("(check-sat)")
    L.append("(get-value (" + " ".join([f"A0_{i} A1_{i}" for i in range(10, 22)] + [f"E0_{i} E1_{i}" for i in range(11, 22)]) + "))")
    return "\n".join(L) + "\n"

def run_bz(job):
    idx, name, is_b31, lf, rt, pin_l, inc_w, extra_args, tout = job
    smt = build_smt2(is_b31, lf, rt, pin_l, inc_w)
    p = f"/tmp/r39_25d_{os.getpid()}_{idx}.smt2"
    with open(p, "w") as f: f.write(smt)
    t0 = time.time()
    cmd = ["/opt/homebrew/bin/bitwuzla", f"-t={tout*1000}", "--produce-models"] + extra_args + [p]
    res = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    first = res.stdout.splitlines()[0].strip() if res.stdout.splitlines() else f"ERR({res.returncode}):{res.stderr[:80]}"
    return idx, name, first, dt, res.stdout if first == "sat" else ""

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    v3_fronts = g24.load_v3_fronts(os.path.join(dirp, "v3_19g_frontiers.txt"))
    v3_19l = g24.load_v3_tails(os.path.join(dirp, "v3_19l_de14zero.txt"))
    v2_rt = dict(hdr="V2", smc=-61.53,
        dA={i:(b13.Av1[i]-b13.Av0[i])&M for i in (18,19,20)}, xA={i:b13.Av0[i]^b13.Av1[i] for i in (18,19,20)},
        dE={i:(b13.Ev1[i]-b13.Ev0[i])&M for i in (18,19,20,21)}, xE={i:b13.Ev0[i]^b13.Ev1[i] for i in (18,19,20,21)})
    b31_fronts = d24.load_fronts(os.path.join(dirp, "b31_24e_frontiers.txt"))
    b31_tails  = d24.load_tails(os.path.join(dirp, "b31_24e_tails.txt"))
    f_b31_p1 = next(f for f in b31_fronts if f["par"] == 1)
    b31_best0 = sorted(b31_tails[:-1], key=lambda t: -t["smc"])[0]
    b31_w0 = b31_tails[-1]

    TOUT = 45
    jobs = [
        (0, "V2  concAE pin13..15 (default)",    False, v3_fronts[0], v2_rt,     True,  (),           [],                    TOUT),
        (1, "V2  concAE pin13..15 (preproc)",    False, v3_fronts[0], v2_rt,     True,  (),           ["--preprocess"],      TOUT),
        (2, "b31 [w0] concAE pin13..15 (def)",   True,  f_b31_p1,     b31_w0,    True,  (),           [],                    TOUT),
        (3, "b31 +3.91 concAE pin13..15 (def)",  True,  f_b31_p1,     b31_best0, True,  (),           [],                    TOUT),
        (4, "b31 +3.91 FULL_W pin13..15 (def)",  True,  f_b31_p1,     b31_best0, True,  (12,16,17),   [],                    TOUT),
        (5, "b31 +3.91 concAE FREE_ALL (def)",   True,  f_b31_p1,     b31_best0, False, (),           [],                    TOUT),
        (6, "V3  19l#12 concAE pin13..15 (def)", False, v3_fronts[0], v3_19l[12],True,  (),           [],                    TOUT),
        (7, "V3  19l#2  concAE pin13..15 (def)", False, v3_fronts[0], v3_19l[2], True,  (),           [],                    TOUT),
    ]
    print(f"=== [25d] BITWUZLA WORD-LEVEL SMT (KISSAT/CADICAL) DIRECT CONCRETE AE_14..21 (tout={TOUT}s) ===", flush=True)
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(run_bz, j) for j in jobs]
        for f in as_completed(futs):
            idx, name, st, dt, out = f.result()
            print(f"  [#{idx}] {name:38s}: {st:14s} in {dt:5.2f}s", flush=True)
            if st == "sat":
                with open(os.path.join(dirp, f"r39_25d_SAT_{idx}.txt"), "w") as fp: fp.write(out)

if __name__ == "__main__":
    main()
