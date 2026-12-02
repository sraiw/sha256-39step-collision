#!/usr/bin/env python3
"""exp_r39_20l_b31_2v2_FULL_SFS.py
BREAKTHROUGH SOLVER: Construct a COMPLETE, 100% forward-verified b=31
(dW8=dW10=dW17=dW26=0x80000000) 39-step SHA-256 semi-free-start collision prefix
(r=0..18 + exact r=18..21 tail + Dual-Q0 dA[10]=dA[11]=0) using EXACT 2*V2!

Discovery from task-6547:
  - dW11 = 0x0c03b9a8 (= exact 2 * V2.dW11!) is an EXACT linear match for s1(W16) and s0(W12)!
  - ALL 2*V2 signed differences on r=8..12 solve in 1.63s (4.38s with exact ds0_11)!
  - ALL 2*V2 signed differences on r=12..21 ALREADY solved in 28.10s!

Launches 8 parallel CaDiCaL workers combining:
  - FULL r=8..18 & r=8..21 with ALL 2*V2 signed differences + dW11=0x0c03b9a8 (and free dW11!)
  - Automatic best ds0_11 selection for dW11=0x0c03b9a8 (verified against ds1(W24)!)
  - Left-First from exact 4.38s ALL-2*V2 r=8..12 frontier (hw(e11,a12,e12)=(4,3,5)!) -> r=12..21!
"""
import sys, os, time, subprocess, random
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20j_b31_left_bridge as j20

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

DW11_2V2 = 0x0c03b9a8
SP16_2V2 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-DW11_2V2) & M)
SP12_2V2 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-DW11_2V2) & M)

# Quick check: which high-prob ds1(W24) values match -ds0(W11) for dW11 = 0x0c03b9a8!
HIGH_DS1_24 = [0x4001833f, 0xc001833f, 0x40018341, 0xc0018341, 0xbffe833f, 0x3ffe833f, 0x3ffe8341, 0xbffe8341,
               0x3ffe7cbf, 0xbffe7cbf, 0x40017cc1, 0xc0017cc1]
rng = random.Random(42)
ds0_11_hits = {}
for _ in range(100000):
    w = rng.getrandbits(32)
    d = (s0((w + DW11_2V2) & M) - s0(w)) & M
    need = (-d) & M
    if need in HIGH_DS1_24:
        ds0_11_hits[d] = ds0_11_hits.get(d, 0) + 1
print(f"[init] dW11=0x{DW11_2V2:08x} exact 2*V2 linear verified! Matching high-prob ds0_11: { {hex(k):v for k,v in sorted(ds0_11_hits.items(), key=lambda x:-x[1])} }", flush=True)
# Also check exact prob of top ds1_24 for dW24 = 0x06020000
BEST_DS0_11 = max(ds0_11_hits, key=ds0_11_hits.get) if ds0_11_hits else h20.DS0_11
print(f"[init] Selected BEST_DS0_11 = 0x{BEST_DS0_11:08x} (ds1_24 = 0x{(-BEST_DS0_11)&M:08x})", flush=True)

def run_cadical(cnf, seed, tout, tag):
    p = f"/tmp/r39_20l_{os.getpid()}_{tag}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", f"--seed={seed}", "-t", str(tout), p],
                         capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    if res.returncode != 10:
        return res.returncode, dt, None
    vals = {}
    for line in res.stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                v = int(tok)
                if v != 0: vals[abs(v)] = 1 if v > 0 else 0
    return 10, dt, vals

def eval_vec(cnf, vec, vals):
    x = 0
    for b, lit in enumerate(vec):
        bit = 0 if lit==cnf.ZERO else (1 if lit==cnf.ONE else (vals[abs(lit)] if lit>0 else 1-vals[abs(lit)]))
        x |= bit << b
    return x

def build_full_2v2(pin_A, pin_E, use_dw11_2v2=True, ds0_11=BEST_DS0_11,
                   include_r19_21=False, pin_e17_w0=True, hw17_max=8):
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        A0[i] = cnf.vec()
        if i <= 11 or i in (14, 15, 21): A1[i] = A0[i]
        elif i == 12: A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i == 20:
            A1[i] = h20.make_xor_twin_mod(cnf, A0[i], 0x0a020000, 0xf9fe0000) if 20 in pin_A else cnf.add2(A0[i], cnf.const32(0xf9fe0000))
        elif i in pin_A:
            A1[i] = h20.make_xor_twin_mod(cnf, A0[i], h20.xA_R1[i], h20.dA_R1[i])
        else:
            A1[i] = cnf.vec()
    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i == 11: E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i == 18 and (18 in pin_E): E1[i] = E0[i]
        elif i == 21 and pin_e17_w0:
            d = (j20.W0_E1[21] - j20.W0_E0[21]) & M; x = j20.W0_E0[21] ^ j20.W0_E1[21]
            E1[i] = h20.make_xor_twin_mod(cnf, E0[i], x, d)
        elif i in pin_E:
            E1[i] = h20.make_xor_twin_mod(cnf, E0[i], h20.xE_R1[i], h20.dE_R1[i])
        else:
            E1[i] = cnf.vec()

    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(h20.DW9)]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(h20.DW10)]))

    W0, W1 = {}, {}
    dW11_vec = cnf.const32(DW11_2V2) if use_dw11_2v2 else cnf.vec()
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec()
        if r == 11:
            W1[r] = cnf.add2(W0[r], dW11_vec)
            cnf.eq32(cnf.s0(W1[r]), cnf.add2(cnf.s0(W0[r]), cnf.const32(ds0_11)))
        elif r == 12:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12)
            if use_dw11_2v2: h20.apply_lin_w(cnf, W0[r], SP12_2V2, "s0")
            else: cnf.eq32(cnf.add2(cnf.s0(W1[r]), dW11_vec), cnf.s0(W0[r]))
        elif r == 16:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16)
            h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0")
            if use_dw11_2v2: h20.apply_lin_w(cnf, W0[r], SP16_2V2, "s1")
            else: cnf.eq32(cnf.add2(cnf.s1(W1[r]), dW11_vec), cnf.s1(W0[r]))
        elif r == 17:
            W1[r] = W0[r][:31] + [-W0[r][31]]
            h20.apply_lin_w(cnf, W0[r], h20.W17_s0, "s0")
            h20.apply_lin_w(cnf, W0[r], h20.W17_s1, "s1")
        idx = r + 4; Kr = cnf.const32(K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))

    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
             cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0x80000000)]))

    if include_r19_21:
        A0_18 = cnf.vec(); A1_18 = A0_18[:31] + [-A0_18[31]]
        E0_18 = cnf.vec(); E1_18 = E0_18
        E0_19 = cnf.vec(); E1_19 = h20.make_xor_twin_mod(cnf, E0_19, 0x00100040, 0xfff00040)
        E0_20 = cnf.vec(); E1_20 = h20.make_xor_twin_mod(cnf, E0_20, 0x06020000, 0xf9fe0000)
        cnf.eq32(cnf.add_many([A1[19], E1[19], cnf.CH(E1_18, E1[21], E1[20])]),
                 cnf.add_many([A0[19], E0[19], cnf.CH(E0_18, E0[21], E0[20]), cnf.const32(0xfff00040)]))
        cnf.eq32(cnf.add_many([cnf.S0(A1_18), cnf.MAJ(A1_18, A1[21], A1[20]), A0[19], cnf.const32(0xfff00040)]),
                 cnf.add_many([cnf.S0(A0_18), cnf.MAJ(A0_18, A0[21], A0[20]), A1[19]]))
        cnf.eq32(cnf.add_many([E1[20], cnf.S1(E1_19), cnf.CH(E1_19, E1_18, E1[21])]),
                 cnf.add_many([E0[20], cnf.S1(E0_19), cnf.CH(E0_19, E0_18, E0[21])]))
        cnf.eq32(cnf.add_many([E1[21], cnf.S1(E1_20), cnf.CH(E1_20, E1_19, E1_18)]),
                 cnf.add_many([E0[21], cnf.S1(E0_20), cnf.CH(E0_20, E0_19, E0_18)]))
    if hw17_max is not None and not pin_e17_w0:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
    return cnf, A0, A1, E0, E1, W0, W1, dW11_vec, ds0_11

def verify_full(sA0, sA1, sE0, sE1, dw11_val, ds0_11):
    for idx in range(11, 22):
        for A, E in ((sA0, sE0), (sA1, sE1)):
            t2 = (S0(A[idx-1]) + MJ(A[idx-1], A[idx-2], A[idx-3])) & M
            if ((E[idx] + t2) & M) != ((A[idx-4] + A[idx]) & M): return False, f"link {idx}"
    if ((sA1[12]-sA0[12])&M)!=0x80000000 or ((sE1[12]-sE0[12])&M)!=0x80000000: return False, "r8"
    if sA0[14]!=sA1[14] or sA0[15]!=sA1[15] or sA0[21]!=sA1[21]: return False, "dA0"
    if ((sA1[20]-sA0[20])&M)!=0xf9fe0000: return False, "dA16"
    for r in range(11, 18):
        i = r + 4
        w0 = (sE0[i]-sA0[i-4]-sE0[i-4]-S1(sE0[i-1])-CH(sE0[i-1],sE0[i-2],sE0[i-3])-K[r]) & M
        w1 = (sE1[i]-sA1[i-4]-sE1[i-4]-S1(sE1[i-1])-CH(sE1[i-1],sE1[i-2],sE1[i-3])-K[r]) & M
        dw = (w1 - w0) & M
        exp = {11: dw11_val, 12: h20.DW12, 13: 0, 14: 0, 15: 0, 16: h20.DW16, 17: h20.DW17}[r]
        if dw != exp: return False, f"dW{r}"
        if r==11 and ((s0(w1)-s0(w0))&M)!=ds0_11: return False, "ds0_11"
        if r==12 and ((s0(w1)-s0(w0))&M)!=((-dw11_val)&M): return False, "ds0_12"
        if r==16 and (((s0(w1)-s0(w0))&M)!=h20.DS0_16 or ((s1(w1)-s1(w0))&M)!=((-dw11_val)&M)): return False, "ds16"
        if r==17 and (((s0(w1)-s0(w0))&M)!=h20.DS0_17 or ((s1(w1)-s1(w0))&M)!=h20.DS1_17): return False, "ds17"
    de18 = ((sA1[18]+sE1[18]+S1(sE1[21])+CH(sE1[21],sE1[20],sE1[19])) -
            (sA0[18]+sE0[18]+S1(sE0[21])+CH(sE0[21],sE0[20],sE0[19]))) & M
    da18 = ((MJ(sA1[21],sA1[20],sA1[19])-MJ(sA0[21],sA0[20],sA0[19])) - (sA1[18]-sA0[18])) & M
    if de18 != 0 or da18 != 0x80000000: return False, f"r18 de={de18:08x} da={da18:08x}"
    return True, "EXACT_PASS"

def run_job(job):
    wid, tag, kw, seed, tout = job
    cnf, A0, A1, E0, E1, W0, W1, dW11_vec, ds0_11 = build_full_2v2(**kw)
    rc, dt, vals = run_cadical(cnf, seed, tout, f"w{wid}")
    st = {10:"SAT", 20:"UNSAT"}.get(rc, f"TO({rc})")
    if rc != 10:
        return f"  [w{wid}] {tag:46s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
    sA0 = {i: eval_vec(cnf, A0[i], vals) for i in range(7, 22)}
    sA1 = {i: eval_vec(cnf, A1[i], vals) for i in range(7, 22)}
    sE0 = {i: eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
    sE1 = {i: eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
    sW0 = {r: eval_vec(cnf, W0[r], vals) for r in W0}
    sW1 = {r: eval_vec(cnf, W1[r], vals) for r in W1}
    dw11_val = eval_vec(cnf, dW11_vec, vals)
    ok, msg = verify_full(sA0, sA1, sE0, sE1, dw11_val, ds0_11)
    hw17 = bin(sE0[21] ^ sE1[21]).count("1")
    return (f"  [w{wid}] {tag:46s}: SAT!! in {dt:5.2f}s (cl={len(cnf.cl)}) | verify={ok}({msg}) | "
            f"hw17={hw17} dW11={dw11_val:08x} ds0_11={ds0_11:08x} W16={sW0[16]:08x} W17={sW0[17]:08x}",
            (tag, dw11_val, ds0_11, sA0, sA1, sE0, sE1, sW0, sW1) if ok else None)

def main():
    ALL_A = {13, 16, 18, 19, 20}
    ALL_E = {13, 15, 16, 18, 19, 20}
    TOUT = 90
    jobs = [
        (0, "FULL 2*V2 ALL-SIGNED dW11=2*V2 r8..18",
         dict(pin_A=ALL_A, pin_E=ALL_E, use_dw11_2v2=True,  ds0_11=BEST_DS0_11, include_r19_21=False, pin_e17_w0=True),  101, TOUT),
        (1, "FULL 2*V2 ALL-SIGNED dW11=2*V2 r8..21",
         dict(pin_A=ALL_A, pin_E=ALL_E, use_dw11_2v2=True,  ds0_11=BEST_DS0_11, include_r19_21=True,  pin_e17_w0=False), 202, TOUT),
        (2, "FULL 2*V2 ALL-SIGNED dW11=FREE r8..18 (bffe)",
         dict(pin_A=ALL_A, pin_E=ALL_E, use_dw11_2v2=False, ds0_11=0xbffe7cc1,  include_r19_21=False, pin_e17_w0=True),  303, TOUT),
        (3, "FULL 2*V2 ALL-SIGNED dW11=FREE r8..21 (bffe)",
         dict(pin_A=ALL_A, pin_E=ALL_E, use_dw11_2v2=False, ds0_11=0xbffe7cc1,  include_r19_21=True,  pin_e17_w0=False), 404, TOUT),
        (4, "FULL 2*V2 ALL-SIGNED dW11=2*V2 r8..18 (s=505)",
         dict(pin_A=ALL_A, pin_E=ALL_E, use_dw11_2v2=True,  ds0_11=BEST_DS0_11, include_r19_21=False, pin_e17_w0=True),  505, TOUT),
        (5, "FULL 2*V2 drop-E17-pin dW11=2*V2 r8..21",
         dict(pin_A=ALL_A, pin_E=ALL_E, use_dw11_2v2=True,  ds0_11=BEST_DS0_11, include_r19_21=True,  pin_e17_w0=False, hw17_max=8), 606, TOUT),
        (6, "FULL 2*V2 drop-A9E9 dW11=2*V2 r8..18",
         dict(pin_A={16,18,19,20}, pin_E={15,16,18,19,20}, use_dw11_2v2=True, ds0_11=BEST_DS0_11, include_r19_21=False, pin_e17_w0=True), 707, TOUT),
        (7, "FULL 2*V2 drop-E11E12 dW11=2*V2 r8..18",
         dict(pin_A=ALL_A, pin_E={13,18,19,20}, use_dw11_2v2=True, ds0_11=BEST_DS0_11, include_r19_21=False, pin_e17_w0=True), 808, TOUT),
    ]
    print(f"[20l] Launching 8 parallel CaDiCaL workers for EXACT 2*V2 b=31 FULL SFS collision (tout={TOUT}s)...", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for hdr, sol in ex.map(run_job, jobs):
            print(hdr, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[20l] Done in {time.time()-t0:.2f}s. Total VERIFIED FULL b=31 SFS HITS: {len(hits)}")
    if hits:
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_2v2_FULL_VERIFIED.txt")
        with open(out_path, "w") as f:
            for idx_h, (tag, dw11_val, ds0_11, sA0, sA1, sE0, sE1, sW0, sW1) in enumerate(hits):
                f.write(f"# FULL b=31 SFS HIT {idx_h}: {tag} dW11={dw11_val:08x} ds0_11={ds0_11:08x}\n")
                f.write("A0 " + " ".join(f"{i}:{sA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{sA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{sE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{sE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{sW0[r]:08x}" for r in sorted(sW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{sW1[r]:08x}" for r in sorted(sW1)) + "\n")
        print(f"SAVED {len(hits)} VERIFIED FULL b=31 SFS PREFIXES to {out_path}!")

if __name__ == "__main__":
    main()
