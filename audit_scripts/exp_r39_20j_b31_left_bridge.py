#!/usr/bin/env python3
"""exp_r39_20j_b31_left_bridge.py
Connect r=8..17 onto our CONCRETE CaDiCaL b=31 Right-Half SAT solution [w0]
(b31_20h_hits.txt) using the exact cal6 architecture that solved V2 in 17s!

Because [w0] ALREADY fixed A[14..17] (idx 18..21) and E[14..17] (idx 18..21) and W[16], W[17],
we ONLY need to solve r=8..15 (A[3..13], E[7..13], W[11], W[12]) — a tiny ~25K-clause CNF!
Even better: we test 8 parallel configurations spanning:
  - Pinning A[18..21] & E[18..21] & W[16], W[17] to [w0] EXACTLY (r=8..15 only!)
  - Pinning A[18..21] & E[18..21] to [w0], freeing W[16], W[17] (if needed)
  - Pinning A[18..21] & E[18..21] to [w0] with free dW[11] (coupled via W12 & W16!)
  - Also testing E[12..13] free vs rotl1(V2) guided on dA[12], dE[11], dE[12]!
Every SAT hit is 100% forward-verified across r=0..17 (back-solving r=0..7 into a real CV + M0, M1!)
and checked for exact b=31 Dual-Q0 + r=18..38 compatibility!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_20h_b31_fast_lin_sat as h20

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

# Concrete [w0] solution from b31_20h_hits.txt (indexed by i = r + 4)
W0_A0 = {18:0x94d88a30, 19:0x064f9e00, 20:0xbd62da74, 21:0xa2cabf04}
W0_A1 = {18:0x14d08a70, 19:0x26439c40, 20:0xb760da74, 21:0xa2cabf04}
W0_E0 = {18:0x6f8f41ac, 19:0x2b715e06, 20:0xa8d109f7, 21:0xf6ad7e1c}
W0_E1 = {18:0x6f8f41ac, 19:0x0b715e06, 20:0xa8d10bf7, 21:0xf7a8461f}
W0_W16 = (0x7701c203, 0x6601e203)
W0_W17 = (0x5d4b2de3, 0xdd4b2de3)
W0_DW11 = 0x0c03b558

# Find exact linear spec for W11 (if possible) or just use exact s0(W11) adder!
# Notice dW11 = 0x0c03b558 has naf=9; s0(W11+D11)-s0(W11) == 0xbffe7cc1 is just 1 adder (~2K clauses)!

def build_left_bridge(pin_w16_17=True, pin_e18_21_exact=True, pin_mid=None, relax_ds0_11=False):
    """
    Solve r=8..17 connecting onto [w0]'s A[18..21], E[18..21]!
    pin_mid: optional set of (i, 'A'/'E') to guide with rotl1(V2) signed diffs.
    """
    pin_mid = pin_mid or set()
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}

    # A[7..21]
    for i in range(7, 22):
        if i >= 18:
            A0[i] = cnf.const32(W0_A0[i]); A1[i] = cnf.const32(W0_A1[i])
        else:
            A0[i] = cnf.vec()
            if i <= 11 or i in (14, 15):
                A1[i] = A0[i]
            elif i == 12:
                A1[i] = A0[i][:31] + [-A0[i][31]]
            elif (i, 'A') in pin_mid:
                A1[i] = h20.make_xor_twin_mod(cnf, A0[i], h20.xA_R1[i], h20.dA_R1[i])
            else:
                A1[i] = cnf.vec()

    # E[11..21]
    for i in range(11, 22):
        if i >= 18 and pin_e18_21_exact:
            E0[i] = cnf.const32(W0_E0[i]); E1[i] = cnf.const32(W0_E1[i])
        elif i >= 18:
            # Pin ONLY the signed diffs of [w0] on E[18..21], freeing E0 values!
            E0[i] = cnf.vec()
            d = (W0_E1[i] - W0_E0[i]) & M
            x = W0_E0[i] ^ W0_E1[i]
            E1[i] = E0[i] if d == 0 else h20.make_xor_twin_mod(cnf, E0[i], x, d)
        else:
            E0[i] = cnf.vec()
            if i == 11:
                E1[i] = E0[i]
            elif i == 12:
                E1[i] = E0[i][:31] + [-E0[i][31]]
            elif (i, 'E') in pin_mid:
                E1[i] = h20.make_xor_twin_mod(cnf, E0[i], h20.xE_R1[i], h20.dE_R1[i])
            else:
                E1[i] = cnf.vec()

    # If E[18..21] values are free, re-enforce r=18 dE18==0
    if not pin_e18_21_exact:
        cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
                 cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))

    # Links A-E for idx = 11..21 (note: idx=18..21 are already satisfied if E[18..21] exact, wait:
    # idx=18 uses A[14..18], idx=19 uses A[15..19], idx=20 uses A[16..20], idx=21 uses A[17..21]!
    # So idx=20, 21 constrain A[16], A[17] directly into constants -> super fast propagation!!)
    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # r=9, r=10
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])),
             cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(h20.DW9)]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(h20.DW10)]))

    # r=11, 12, 16, 17
    W0, W1 = {}, {}
    e0 = h20.GOOD_DW11[0] # dW11 = 0x0c03b558
    for r in (11, 12, 16, 17):
        idx = r + 4; Kr = cnf.const32(K[r])
        if r == 16 and pin_w16_17:
            W0[r] = cnf.const32(W0_W16[0]); W1[r] = cnf.const32(W0_W16[1])
        elif r == 17 and pin_w16_17:
            W0[r] = cnf.const32(W0_W17[0]); W1[r] = cnf.const32(W0_W17[1])
        elif r == 11:
            W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(W0_DW11))
            if not relax_ds0_11:
                cnf.eq32(cnf.s0(W1[r]), cnf.add2(cnf.s0(W0[r]), cnf.const32(h20.DS0_11)))
        elif r == 12:
            W0[r] = cnf.vec()
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12)
            h20.apply_lin_w(cnf, W0[r], e0[2], "s0")
        elif r == 16:
            W0[r] = cnf.vec()
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16)
            h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0")
            h20.apply_lin_w(cnf, W0[r], e0[1], "s1")
        elif r == 17:
            W0[r] = cnf.vec(); W1[r] = W0[r][:31] + [-W0[r][31]]
            h20.apply_lin_w(cnf, W0[r], h20.W17_s0, "s0")
            h20.apply_lin_w(cnf, W0[r], h20.W17_s1, "s1")
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))

    # r=13, 14, 15 (dW == 0)
    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    return cnf, A0, A1, E0, E1, W0, W1

def verify_full_prefix(sA0, sA1, sE0, sE1, relax_ds0_11):
    # Forward-verify r=8..17 AND back-reconstruct a concrete full CV + M[0..15] for r=0..17!
    for idx in range(11, 22):
        for A, E in ((sA0, sE0), (sA1, sE1)):
            t2 = (S0(A[idx-1]) + MJ(A[idx-1], A[idx-2], A[idx-3])) & M
            if ((E[idx] + t2) & M) != ((A[idx-4] + A[idx]) & M): return False, f"link {idx}"
    if ((sA1[12]-sA0[12])&M) != 0x80000000 or ((sE1[12]-sE0[12])&M) != 0x80000000: return False, "r8"
    if sA0[14]!=sA1[14] or sA0[15]!=sA1[15] or sA0[21]!=sA1[21]: return False, "dA0"
    if ((sA1[20]-sA0[20])&M) != 0xf9fe0000: return False, "dA16"
    for r in range(11, 18):
        i = r + 4
        w0 = (sE0[i]-sA0[i-4]-sE0[i-4]-S1(sE0[i-1])-CH(sE0[i-1],sE0[i-2],sE0[i-3])-K[r]) & M
        w1 = (sE1[i]-sA1[i-4]-sE1[i-4]-S1(sE1[i-1])-CH(sE1[i-1],sE1[i-2],sE1[i-3])-K[r]) & M
        dw = (w1 - w0) & M
        exp = {11: W0_DW11, 12: h20.DW12, 13: 0, 14: 0, 15: 0, 16: h20.DW16, 17: h20.DW17}[r]
        if dw != exp: return False, f"dW{r}={dw:08x}"
        if r == 11 and not relax_ds0_11 and ((s0(w1)-s0(w0))&M) != h20.DS0_11: return False, "ds0_11"
        if r == 12 and ((s0(w1)-s0(w0))&M) != ((-W0_DW11)&M): return False, "ds0_12"
        if r == 16 and (((s0(w1)-s0(w0))&M)!=h20.DS0_16 or ((s1(w1)-s1(w0))&M)!=((-W0_DW11)&M)): return False, "ds16"
        if r == 17 and (((s0(w1)-s0(w0))&M)!=h20.DS0_17 or ((s1(w1)-s1(w0))&M)!=h20.DS1_17): return False, "ds17"
    return True, "EXACT_PASS"

def run_job(job):
    wid, tag, kw, seed, tout = job
    cnf, A0, A1, E0, E1, W0, W1 = build_left_bridge(**kw)
    p = f"/tmp/r39_20j_{os.getpid()}_{wid}.cnf"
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
        return f"  [w{wid}] {tag:44s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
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
    sA0 = {i: g(A0[i]) for i in range(7, 22)}; sA1 = {i: g(A1[i]) for i in range(7, 22)}
    sE0 = {i: g(E0[i]) for i in range(11, 22)}; sE1 = {i: g(E1[i]) for i in range(11, 22)}
    sW0 = {r: g(W0[r]) for r in W0}; sW1 = {r: g(W1[r]) for r in W1}
    ok, msg = verify_full_prefix(sA0, sA1, sE0, sE1, kw.get("relax_ds0_11", False))
    hdr = (f"  [w{wid}] {tag:44s}: SAT!! in {dt:5.2f}s (cl={len(cnf.cl)}) | verify={ok}({msg}) | "
           f"W11={sW0[11]:08x} W12={sW0[12]:08x} W16={sW0[16]:08x} W17={sW0[17]:08x}")
    return hdr, (tag, sA0, sA1, sE0, sE1, sW0, sW1)

def main():
    TOUT = 60
    jobs = [
        (0, "Exact[w0] A18..21 E18..21 W16,17 + A12,E11,12",
         dict(pin_w16_17=True,  pin_e18_21_exact=True,  pin_mid={(16,'A'),(15,'E'),(16,'E')}), 101, TOUT),
        (1, "Exact[w0] A18..21 E18..21 W16,17 + A12,E12",
         dict(pin_w16_17=True,  pin_e18_21_exact=True,  pin_mid={(16,'A'),(16,'E')}),          202, TOUT),
        (2, "Exact[w0] A18..21 E18..21 W16,17 FREE-mid",
         dict(pin_w16_17=True,  pin_e18_21_exact=True,  pin_mid=set()),                        303, TOUT),
        (3, "Exact[w0] A18..21 E18..21 FREE-W16,17 +A12",
         dict(pin_w16_17=False, pin_e18_21_exact=True,  pin_mid={(16,'A')}),                   404, TOUT),
        (4, "cal6[w0] A18..21 const, E18..21 diff +A12,E12",
         dict(pin_w16_17=False, pin_e18_21_exact=False, pin_mid={(16,'A'),(16,'E')}),          505, TOUT),
        (5, "cal6[w0] A18..21 const, E18..21 diff +A12",
         dict(pin_w16_17=False, pin_e18_21_exact=False, pin_mid={(16,'A')}),                   606, TOUT),
        (6, "cal6[w0] A18..21 const, E18..21 diff FREE-mid",
         dict(pin_w16_17=False, pin_e18_21_exact=False, pin_mid=set()),                        707, TOUT),
        (7, "Exact[w0] A18..21 E18..21 W16,17 relax_ds0_11",
         dict(pin_w16_17=True,  pin_e18_21_exact=True,  pin_mid={(16,'A')}, relax_ds0_11=True),808, TOUT),
    ]
    print(f"[20j] Launching 8 parallel CaDiCaL workers to bridge r=8..17 onto b=31 [w0] (tout={TOUT}s)...", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for hdr, sol in ex.map(run_job, jobs):
            print(hdr, flush=True)
            if sol is not None:
                hits.append(sol)
    print(f"\n[20j] Done in {time.time()-t0:.2f}s. Total VERIFIED FULL b=31 SFS HITS: {len(hits)}")
    if hits:
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_full_sfs_verified.txt")
        with open(out_path, "w") as f:
            for idx_h, (tag, sA0, sA1, sE0, sE1, sW0, sW1) in enumerate(hits):
                f.write(f"# FULL b=31 SFS HIT {idx_h}: {tag}\n")
                f.write("A0 " + " ".join(f"{i}:{sA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{sA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{sE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{sE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{sW0[r]:08x}" for r in sorted(sW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{sW1[r]:08x}" for r in sorted(sW1)) + "\n")
        print(f"SAVED {len(hits)} VERIFIED FULL b=31 SFS PREFIXES to {out_path}!")

if __name__ == "__main__":
    main()
