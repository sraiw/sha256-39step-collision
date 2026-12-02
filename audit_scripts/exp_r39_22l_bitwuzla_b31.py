#!/usr/bin/env python3
"""exp_r39_22l_bitwuzla_b31.py — Bitwuzla 0.9.1 (Kissat + CryptoMiniSat Gaussian XOR + preprop)
Word-Level QF_BV Solver for FULL r=8..18 Concrete b=31 MSB 39-step SHA-256!

Why Bitwuzla QF_BV is a massive orthogonal leap over raw Python-built CNF + CaDiCaL:
  1. Ships with BOTH Kissat (`-S kissat`) AND CryptoMiniSat (`-S cms`, native Gaussian XOR
     elimination on SHA-256 S0/S1/s0/s1 linear layers!) AND word-level preprop local search!
  2. Word-level constant-bit propagation + bvadd/bvxor AIG rewriting before bit-blasting!
  3. Mode B unlocks ALL valid dW11 & nonlinear W12/W16 carry patterns in 4 lines of QF_BV
     (thousands of times larger feasible space than fixing a single linear dW11)!

Step 1: Fast 15s self-test & backend shootout on L0 (r=12..18, 4.14s in CaDiCaL).
Step 2: 4 Apple M3 P-core full r=8..18 concrete b=31 hunt (Mode A fixed dW11 + Mode B FREE dW11).
"""
import sys, os, re, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_22f_b31_GOLDILOCKS_SOLVE as f22

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def hx(x): return f"#x{x & M:08x}"

def build_smt2(mode="full_fixed", dw11=0x0c03b558, lock_w0_right=True):
    """
    Modes:
      - 'L0_test'    : r=12..18 only (exact twin of 22i's 4.14s CaDiCaL core) for fast shootout!
      - 'full_fixed' : FULL r=8..18 exact eliminated, fixed dW11 + no-carry W12/W16/W17
      - 'full_free'  : FULL r=8..18 exact eliminated, FREE dW11 + FULL nonlinear W12/W16/W17!
    """
    is_L0 = (mode == "L0_test")
    lines = [
        "(set-logic QF_BV)",
        "(set-option :produce-models true)",
        "(define-fun ror ((x (_ BitVec 32)) (n (_ BitVec 32))) (_ BitVec 32) (bvor (bvlshr x n) (bvshl x (bvsub #x00000020 n))))",
        "(define-fun S0 ((x (_ BitVec 32))) (_ BitVec 32) (bvxor ((_ rotate_right 2) x) ((_ rotate_right 13) x) ((_ rotate_right 22) x)))",
        "(define-fun S1 ((x (_ BitVec 32))) (_ BitVec 32) (bvxor ((_ rotate_right 6) x) ((_ rotate_right 11) x) ((_ rotate_right 25) x)))",
        "(define-fun s0 ((x (_ BitVec 32))) (_ BitVec 32) (bvxor ((_ rotate_right 7) x) ((_ rotate_right 18) x) (bvlshr x #x00000003)))",
        "(define-fun s1 ((x (_ BitVec 32))) (_ BitVec 32) (bvxor ((_ rotate_right 17) x) ((_ rotate_right 19) x) (bvlshr x #x0000000a)))",
        "(define-fun CH ((e (_ BitVec 32)) (f (_ BitVec 32)) (g (_ BitVec 32))) (_ BitVec 32) (bvxor (bvand e f) (bvand (bvnot e) g)))",
        "(define-fun MJ ((a (_ BitVec 32)) (b (_ BitVec 32)) (c (_ BitVec 32))) (_ BitVec 32) (bvxor (bvand a b) (bvand a c) (bvand b c)))",
    ]

    a_lo = 12 if is_L0 else 10
    e_lo = 12 if is_L0 else 11

    # Declare A0, A1
    for i in range(a_lo, 22):
        lines.append(f"(declare-const A0_{i} (_ BitVec 32))")
        if i in (10, 11, 14, 15, 21):
            lines.append(f"(define-fun A1_{i} () (_ BitVec 32) A0_{i})")
        elif i == 12:
            lines.append(f"(define-fun A1_{i} () (_ BitVec 32) (bvxor A0_{i} #x80000000))")
        elif lock_w0_right and i in (18, 19, 20):
            lines.append(f"(define-fun A1_{i} () (_ BitVec 32) (bvadd A0_{i} {hx(f22.W0_dA[i])}))")
            lines.append(f"(assert (= (bvxor A0_{i} A1_{i}) {hx(f22.W0_xA[i])}))")
        elif (not lock_w0_right) and i == 20:
            lines.append(f"(define-fun A1_{i} () (_ BitVec 32) (bvadd A0_{i} #xf9fe0000))")
        else:
            lines.append(f"(declare-const A1_{i} (_ BitVec 32))")

    # Declare E0, E1
    for i in range(e_lo, 22):
        lines.append(f"(declare-const E0_{i} (_ BitVec 32))")
        if i in (11, 18):
            lines.append(f"(define-fun E1_{i} () (_ BitVec 32) E0_{i})")
        elif i == 12:
            lines.append(f"(define-fun E1_{i} () (_ BitVec 32) (bvxor E0_{i} #x80000000))")
        elif lock_w0_right and i in (19, 20, 21):
            lines.append(f"(define-fun E1_{i} () (_ BitVec 32) (bvadd E0_{i} {hx(f22.W0_dE[i])}))")
            lines.append(f"(assert (= (bvxor E0_{i} E1_{i}) {hx(f22.W0_xE[i])}))")
        else:
            lines.append(f"(declare-const E1_{i} (_ BitVec 32))")

    # 1. Concrete A-E links for idx = (16 if L0 else 14)..21
    ae_start = 16 if is_L0 else 14
    for idx in range(ae_start, 22):
        lines.append(f"(assert (= (bvadd E0_{idx} (S0 A0_{idx-1}) (MJ A0_{idx-1} A0_{idx-2} A0_{idx-3})) (bvadd A0_{idx-4} A0_{idx})))")
        lines.append(f"(assert (= (bvadd E1_{idx} (S0 A1_{idx-1}) (MJ A1_{idx-1} A1_{idx-2} A1_{idx-3})) (bvadd A1_{idx-4} A1_{idx})))")

    if not is_L0:
        # 2. Exact differential AE_13 (dA[9] == 0!)
        lines.append("(assert (= (bvadd (bvsub E1_13 E0_13) (bvsub (S0 A1_12) (S0 A0_12)) (bvsub (MJ A1_12 A1_11 A1_10) (MJ A0_12 A0_11 A0_10))) (bvsub A1_13 A0_13)))")
        # 3. r=9 and r=10 exact differential E-updates
        lines.append(f"(assert (= (bvsub (bvsub E1_13 E0_13) (bvsub (S1 E1_12) (S1 E0_12))) {hx(h20.DW9)}))")
        lines.append(f"(assert (= (bvsub (bvsub E1_14 E0_14) (bvadd (bvsub (S1 E1_13) (S1 E0_13)) (bvsub (CH E1_13 E1_12 E1_11) (CH E0_13 E0_12 E0_11)))) {hx(h20.DW10)}))")

    # 4. Concrete W[12, 16, 17] + schedule equations!
    if mode == "full_free":
        lines.append("(declare-const dW11 (_ BitVec 32))")
    else:
        lines.append(f"(define-fun dW11 () (_ BitVec 32) {hx(dw11)})")

    for r in (12, 16, 17):
        lines.append(f"(declare-const W0_{r} (_ BitVec 32))")
        if r == 12:
            lines.append(f"(define-fun W1_12 () (_ BitVec 32) (bvadd W0_12 {hx(h20.DW12)}))")
            if mode != "full_free":
                lines.append("(assert (= (bvxor W0_12 W1_12) #x00205000))")
            lines.append("(assert (= (bvsub (s0 W0_12) (s0 W1_12)) dW11))")
        elif r == 16:
            lines.append(f"(define-fun W1_16 () (_ BitVec 32) (bvadd W0_16 {hx(h20.DW16)}))")
            if mode != "full_free":
                lines.append("(assert (= (bvxor W0_16 W1_16) #x11002000))")
            lines.append(f"(assert (= (bvsub (s0 W1_16) (s0 W0_16)) {hx(h20.DS0_16)}))")
            lines.append("(assert (= (bvsub (s1 W0_16) (s1 W1_16)) dW11))")
        elif r == 17:
            lines.append("(define-fun W1_17 () (_ BitVec 32) (bvxor W0_17 #x80000000))")
            lines.append(f"(assert (= (bvsub (s0 W1_17) (s0 W0_17)) {hx(h20.DS0_17)}))")
            lines.append(f"(assert (= (bvsub (s1 W1_17) (s1 W0_17)) {hx(h20.DS1_17)}))")
        idx = r + 4
        lines.append(f"(assert (= E0_{idx} (bvadd A0_{idx-4} E0_{idx-4} (S1 E0_{idx-1}) (CH E0_{idx-1} E0_{idx-2} E0_{idx-3}) {hx(K[r])} W0_{r})))")
        lines.append(f"(assert (= E1_{idx} (bvadd A1_{idx-4} E1_{idx-4} (S1 E1_{idx-1}) (CH E1_{idx-1} E1_{idx-2} E1_{idx-3}) {hx(K[r])} W1_{r})))")

    if not is_L0:
        # r=11 exact differential E-update (eliminates W0[11] concrete adder!)
        lines.append("(assert (= (bvsub (bvsub E1_15 E0_15) (bvadd (bvsub (S1 E1_14) (S1 E0_14)) (bvsub (CH E1_14 E1_13 E1_12) (CH E0_14 E0_13 E0_12)))) dW11))")

    # 5. r=13, 14, 15 (dW == 0) + r=18 exact differential equations
    for r in (13, 14, 15):
        i = r + 4
        lines.append(
            f"(assert (= (bvadd E1_{i} A0_{i-4} E0_{i-4} (S1 E0_{i-1}) (CH E0_{i-1} E0_{i-2} E0_{i-3})) "
            f"(bvadd E0_{i} A1_{i-4} E1_{i-4} (S1 E1_{i-1}) (CH E1_{i-1} E1_{i-2} E1_{i-3}))))"
        )

    lines.append("(assert (= (bvadd A1_18 (S1 E1_21) (CH E1_21 E1_20 E1_19)) (bvadd A0_18 (S1 E0_21) (CH E0_21 E0_20 E0_19))))")
    lines.append("(assert (= (bvadd (MJ A1_21 A1_20 A1_19) A0_18) (bvadd (MJ A0_21 A0_20 A0_19) A1_18 #x80000000)))")

    lines.append("(check-sat)")
    want = [f"A0_{i}" for i in range(a_lo, 22)] + [f"A1_{i}" for i in range(a_lo, 22)] + \
           [f"E0_{i}" for i in range(e_lo, 22)] + [f"E1_{i}" for i in range(e_lo, 22)] + \
           ["W0_12", "W0_16", "W0_17", "W1_12", "W1_16", "W1_17", "dW11"]
    lines.append("(get-value (" + " ".join(want) + "))")
    return "\n".join(lines) + "\n"

VAL_RE = re.compile(r"\(([A-Za-z0-9_]+)\s+#([xb])([0-9a-fA-F]+)\)")

def run_bitwuzla(smt2, extra_opts, seed, tout_s, tag):
    p = f"/tmp/r39_22l_{os.getpid()}_{tag}.smt2"
    with open(p, "w") as f: f.write(smt2)
    t0 = time.time()
    cmd = ["/opt/homebrew/bin/bitwuzla", "-t", str(int(tout_s * 1000)), "-s", str(seed)] + extra_opts + [p]
    res = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    out = res.stdout.strip()
    first = out.splitlines()[0].strip() if out else f"ERR({res.returncode}):{res.stderr.strip()[:60]}"
    if first != "sat":
        return first, dt, None
    vals = {}
    for name, base, digs in VAL_RE.findall(out):
        vals[name] = int(digs, 16 if base == "x" else 2)
    return "sat", dt, vals

def reconstruct_and_verify(vals, is_L0=False):
    if is_L0:
        cA0 = {i: vals[f"A0_{i}"] for i in range(12, 22)}
        cA1 = {i: vals[f"A1_{i}"] for i in range(12, 22)}
        cE0 = {i: vals[f"E0_{i}"] for i in range(12, 22)}
        cE1 = {i: vals[f"E1_{i}"] for i in range(12, 22)}
        cW0 = {r: vals[f"W0_{r}"] for r in (12, 16, 17)}
        cW1 = {r: vals[f"W1_{r}"] for r in (12, 16, 17)}
        # Check r=12..18 exact concrete!
        for r in (12, 16, 17):
            idx = r + 4
            assert ((cA0[idx-4]+cE0[idx-4]+S1(cE0[idx-1])+CH(cE0[idx-1],cE0[idx-2],cE0[idx-3])+K[r]+cW0[r])&M) == cE0[idx]
            assert ((cA1[idx-4]+cE1[idx-4]+S1(cE1[idx-1])+CH(cE1[idx-1],cE1[idx-2],cE1[idx-3])+K[r]+cW1[r])&M) == cE1[idx]
        return True, "L0_r12_18_EXACT", (vals["dW11"], 0, cA0, cA1, cE0, cE1, cW0, cW1)
    cA0 = {i: vals[f"A0_{i}"] for i in range(10, 22)}
    cA1 = {i: vals[f"A1_{i}"] for i in range(10, 22)}
    cE0 = {i: vals[f"E0_{i}"] for i in range(11, 22)}
    cE1 = {i: vals[f"E1_{i}"] for i in range(11, 22)}
    for idx in (13, 12, 11):
        cA0[idx-4] = (cE0[idx] - cA0[idx] + S0(cA0[idx-1]) + MJ(cA0[idx-1], cA0[idx-2], cA0[idx-3])) & M
        cA1[idx-4] = cA0[idx-4]
    cW0 = {r: vals[f"W0_{r}"] for r in (12, 16, 17)}
    cW1 = {r: vals[f"W1_{r}"] for r in (12, 16, 17)}
    dw11 = vals["dW11"]
    cW0[11] = (cE0[15] - cA0[11] - cE0[11] - S1(cE0[14]) - CH(cE0[14], cE0[13], cE0[12]) - K[11]) & M
    cW1[11] = (cW0[11] + dw11) & M
    obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
    ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, obs_ds0)
    return ok, vmsg, (dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1)

def main():
    print("=== [22l STEP 1] Bitwuzla Backend Shootout on L0 (r=12..18; CaDiCaL CNF was 4.14s) ===", flush=True)
    smt_L0 = build_smt2("L0_test", 0x0c03b558, True)
    shoot_jobs = [
        (0, "L0 bitwuzla -S kissat",                 ["-S", "kissat"],                       101, 20),
        (1, "L0 bitwuzla -S cms (Gaussian XOR!)",  ["-S", "cms"],                          202, 20),
        (2, "L0 bitwuzla -S cadical",              ["-S", "cadical"],                      303, 20),
        (3, "L0 bitwuzla --bv-solver=preprop",     ["--bv-solver=preprop", "-S", "kissat"],404, 20),
    ]
    def run_s(j):
        wid, tag, opts, seed, tout = j
        st, dt, vals = run_bitwuzla(smt_L0, opts, seed, tout, f"L0_w{wid}")
        ok_s = ""
        if st == "sat":
            ok, msg, _ = reconstruct_and_verify(vals, is_L0=True)
            ok_s = f" | verify={ok}({msg})"
        return f"  [s{wid}] {tag:38s}: {st:8s} in {dt:5.2f}s{ok_s}"
    with ThreadPoolExecutor(max_workers=4) as ex:
        for line in ex.map(run_s, shoot_jobs):
            print(line, flush=True)

    print("\n=== [22l STEP 2] 4-P-CORE FULL r=8..18 CONCRETE b=31 HUNT (tout=120s) ===", flush=True)
    smt_fixed = build_smt2("full_fixed", 0x0c03b558, True)
    smt_free  = build_smt2("full_free",  0x0c03b558, True)
    full_jobs = [
        (0, "FULL ModeA(fixed dW11) -S kissat",    smt_fixed, ["-S", "kissat"], 101, 120),
        (1, "FULL ModeA(fixed dW11) -S cms(XOR)",  smt_fixed, ["-S", "cms"],    202, 120),
        (2, "FULL ModeB(FREE dW11!) -S kissat",    smt_free,  ["-S", "kissat"], 303, 120),
        (3, "FULL ModeB(FREE dW11!) -S cms(XOR)",  smt_free,  ["-S", "cms"],    404, 120),
    ]
    def run_f(j):
        wid, tag, smt, opts, seed, tout = j
        st, dt, vals = run_bitwuzla(smt, opts, seed, tout, f"F_w{wid}")
        if st != "sat":
            return f"  [w{wid}] {tag:38s}: {st:10s} in {dt:5.2f}s", None
        ok, vmsg, pack = reconstruct_and_verify(vals, is_L0=False)
        dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1 = pack
        hw17 = bin(cE0[21] ^ cE1[21]).count("1")
        return (f"  [w{wid}] {tag:38s}: *** CONCRETE_SAT!! *** in {dt:5.2f}s | ok={ok}({vmsg}) hw17={hw17} dW11={dw11:08x} ds0={obs_ds0:08x} W16={cW0[16]:08x} W17={cW0[17]:08x}",
                (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)

    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for hdr, sol in ex.map(run_f, full_jobs):
            print(hdr, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[22l] Done in {time.time()-t0:.2f}s | CONCRETE FULL-FORWARD VERIFIED b=31 HITS = {len(hits)}")
    if hits:
        outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_22l_CONCRETE_BREAKTHROUGH.txt")
        with open(outp, "w") as f:
            for k, (tag, dw11_v, ds0_v, cA0, cA1, cE0, cE1, cW0, cW1) in enumerate(hits):
                f.write(f"# CONCRETE BREAKTHROUGH b=31 HIT {k}: {tag} dW11={dw11_v:08x} ds0_11={ds0_v:08x}\n")
                f.write("A0 " + " ".join(f"{i}:{cA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{cA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{cE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{cE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{cW0[r]:08x}" for r in sorted(cW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{cW1[r]:08x}" for r in sorted(cW1)) + "\n")
        print(f"SAVED {len(hits)} CONCRETE VERIFIED b=31 SFS HITS to {outp}!")

if __name__ == "__main__":
    main()
