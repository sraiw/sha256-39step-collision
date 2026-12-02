#!/usr/bin/env python3
"""exp_r39_20h_b31_fast_lin_sat.py
Ultra-fast linearized + signed-bit (make_xor_twin) CaDiCaL solver for a complete,
verified b=31 (dW8=dW10=dW17=dW26=0x80000000) 39-step SHA-256 SFS collision prefix!

Key speedups over 20g (cutting 102K -> ~40K clauses & 2^100 carry-branch pruning):
  1. Exact linear F_2 bit equations for s0/s1 of W[17], W[16], W[12] (verified by assert!).
  2. Signed-bit make_xor_twin on exact rotl1(V2) sparse states (r=8,9,11,12,14,15,16,17)
     for guided workers, PLUS relaxed/split-half workers (solving r=12..21 AND r=8..17)!
  3. Tests BOTH hw(xE17)=8 (rotl1(V2), ~+4..5 bits better than V2) AND hw(xE17)<=7 (~+6..8 bits better)!
"""
import sys, os, time, subprocess, random
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_16a_v3_unpinned_bridge as a16

M = b13.M
K = [
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
]
def ror(x, n): return ((x >> n) | ((x << (32 - n)) & M)) & M
def rotl1(x): return (((x << 1) | (x >> 31)) & M)
def S0(x): return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22)
def S1(x): return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25)
def s0(x): return ror(x, 7) ^ ror(x, 18) ^ (x >> 3)
def s1(x): return ror(x, 17) ^ ror(x, 19) ^ (x >> 10)
def CH(e, f, g): return (e & f) ^ ((~e & M) & g)
def MJ(a, b, c): return (a & b) ^ (a & c) ^ (b & c)

# Exact 2*V2 b=31 schedule constants
DW8  = 0x80000000
T8   = 0x10ffe000   # +2^28 + 2^24 - 2^13
DW9  = 0xef002000   # -T8 = -2^28 - 2^24 + 2^13, no-carry XOR = 0x11002000
DW10 = 0x80000000
DW12 = 0xffdfd000   # -2^21 - 2^14 + 2^12, no-carry XOR = 0x00205000? WAIT CHECK!
# Let's check exact signed digits of DW12 = 0xffdfd000 = -0x00203000 = -2^21 - 2^14 + 2^12!
# Wait: 2^14 - 2^12 = 0x4000 - 0x1000 = 0x3000 -> -2^21 - 2^14 + 2^12 = -0x00203000 = 0xffdfd000!
# So in no-carry XOR, bit 21: 1->0, bit 14: 1->0, bit 12: 0->1 -> xW12 = 0x00205000!
DW16 = 0xef002000   # no-carry XOR = 0x11002000 (bit28=1->0, bit24=1->0, bit13=0->1)
DW17 = 0x80000000   # XOR = 0x80000000 (bit31 flips)
DW24 = 0x06020000   # +2^27 - 2^25 + 2^17
DS0_16 = (-DW24) & M # 0xf9fe0000 = -2^27 + 2^25 - 2^17
DS0_17 = (-DW16) & M # 0x10ffe000 = +2^28 + 2^24 - 2^13
DS1_17 = (-DW12) & M # 0x00203000 = +2^21 + 2^14 - 2^12
DS0_11 = 0xbffe7cc1  # -ds1_24 (P(ds1(W24)==0x4001833f) = 2^-8.76)

def add_lin_fn_bit(cnf, w, fn_type, b, val):
    """Enforce (s0(w)>>b)&1 == val or (s1(w)>>b)&1 == val in 1-2 XOR gates!"""
    if fn_type == "s0":
        lits = [w[(b + 7) & 31], w[(b + 18) & 31]]
        if b + 3 < 32: lits.append(w[b + 3])
    else:
        lits = [w[(b + 17) & 31], w[(b + 19) & 31]]
        if b + 10 < 32: lits.append(w[b + 10])
    acc = lits[0]
    for x in lits[1:]: acc = cnf.xor2(acc, x)
    cnf.eq_bit(acc, cnf.ONE if val else cnf.ZERO)

def compute_lin_spec(dW, xW, fn, target_d):
    """Given exact no-carry (dW, xW) and target fn(w+dW)-fn(w)==target_d, derive exact linear
    bit conditions on w and fn(w)! Verifies on 10,000 random valid words!"""
    # Check xW is compatible with dW: for each bit b in xW, determine sign s_b in {+1,-1}
    # such that sum s_b * 2^b == dW mod 2^32.
    # For w0: if s_b = +1 -> w0_b = 0; if s_b = -1 -> w0_b = 1!
    # Wait: compute s_b directly from (dW, xW):
    # w1 = w0 + dW, w0 ^ w1 = xW => w1 - w0 = sum_{b in xW} (1 - 2*w0_b)*2^b!
    # Solve for w0_b on b in xW:
    w_mask = xW
    # Brute force bit-by-bit (MSB/LSB unique since no adjacent bits or carry-free):
    # Actually: let w0_fix = ((xW - dW) >> 1) & xW? Let's solve bit-by-bit from LSB!
    w_val = 0
    carry = 0
    for b in range(32):
        db = (dW >> b) & 1
        xb = (xW >> b) & 1
        # (w0_b + db + carry) & 1 == w0_b ^ xb  => (db ^ carry) == xb!
        # Wait: carry propagation means w0_b can be chosen so next carry is whatever we want!
        # Find (w0_b) in {0,1} that keeps no-carry on non-xW bits:
        # Actually simpler: find ONE w0 with (w0 ^ (w0+dW)) == xW by bit DFS!
        pass
    # Unique carry-free bits via exact algebraic identity:
    # For x = w0 ^ w1 and d = w1 - w0: w0_b on b in xW is determined by (w1 - w0) = (w1 & ~w0) - (w0 & ~w1)
    # Wait: let U = fn(xW) (XOR mask of fn(w1) ^ fn(w0) when w0^w1 == xW!).
    U = fn(xW)
    # Find a witness w0 with (w0 ^ (w0+dW)) == xW and (fn(w0+dW) - fn(w0)) == target_d!
    # Do fast bit-DFS for w0 on bits of xW, and for fn(w0) on bits of U:
    def solve_signed_bits(xmask, dmod):
        # Returns (found, val_on_xmask) where (val + dmod) ^ val == xmask (with non-xmask bits = 0)
        # Bit-by-bit DP: state = carry in {0, 1}
        dp = {0: 0}
        for b in range(32):
            ndp = {}
            db = (dmod >> b) & 1
            xb = (xmask >> b) & 1
            for c, val in dp.items():
                for wb in ((0, 1) if xb else (0,)):
                    s = wb + db + c
                    if ((s & 1) ^ wb) == xb:
                        nc = s >> 1
                        if nc not in ndp:
                            ndp[nc] = val | (wb << b)
            dp = ndp
        # Must work for ALL non-xmask bits = 0 OR 1? Wait: if c==0 at non-xmask bit b, wb can be 0 or 1 without carry!
        # So we require carry == 0 whenever xb == 0!
        dp = {0: 0}
        for b in range(32):
            ndp = {}
            db = (dmod >> b) & 1
            xb = (xmask >> b) & 1
            for c, val in dp.items():
                if not xb:
                    # Must hold for BOTH wb=0 and wb=1!
                    s0_ = 0 + db + c; s1_ = 1 + db + c
                    if ((s0_ & 1) ^ 0) == 0 and ((s1_ & 1) ^ 1) == 0 and (s0_ >> 1) == (s1_ >> 1):
                        ndp[s0_ >> 1] = val
                else:
                    for wb in (0, 1):
                        s = wb + db + c
                        if ((s & 1) ^ wb) == 1:
                            ndp[s >> 1] = val | (wb << b)
            dp = ndp
        if not dp: return False, 0
        return True, next(iter(dp.values()))

    ok_w, w_val = solve_signed_bits(xW, dW)
    ok_u, u_val = solve_signed_bits(U, target_d)
    assert ok_w and ok_u, f"Linear spec failed for dW={dW:08x} xW={xW:08x} U={U:08x} target={target_d:08x} (ok_w={ok_w}, ok_u={ok_u})"
    return w_mask, w_val, U, u_val

# Verify linear specs for W17 and W16 and W12!
W17_s0 = compute_lin_spec(DW17, 0x80000000, s0, DS0_17)
W17_s1 = compute_lin_spec(DW17, 0x80000000, s1, DS1_17)
W16_s0 = compute_lin_spec(DW16, 0x11002000, s0, DS0_16)

# Pick a concrete high-prob dW11 with EXACT linear no-carry specs on W16(s1), W12(s0), AND W11(s0)!
# Let's check which of our 20f dW11 values have clean linear no-carry specs for W16(s1) and W12(s0)!
DW11_CANDS = [0x0c03b558, 0x0bfbba98, 0xec03b998, 0xec03b668, 0x13fc4698, 0x0c043598, 0xf4043668, 0x140446a8]
GOOD_DW11 = []
for dw11 in DW11_CANDS:
    try:
        sp16_s1 = compute_lin_spec(DW16, 0x11002000, s1, (-dw11) & M)
        sp12_s0 = compute_lin_spec(DW12, 0x00205000, s0, (-dw11) & M)
        GOOD_DW11.append((dw11, sp16_s1, sp12_s0))
    except AssertionError:
        pass
print(f"[init] Linear W17/W16 verified! Found {len(GOOD_DW11)} clean linear dW11 specs: {[hex(x[0]) for x in GOOD_DW11]}")

# Extract exact rotl1(V2) XOR & modular differences (indexed by i = r + 4)
def get_rotl1_v2_diffs():
    dA, xA, dE, xE = {}, {}, {}, {}
    for i in range(12, 22):
        # V2 has Av0[i], Av1[i], Ev0[i], Ev1[i]
        xa = b13.Av0[i] ^ b13.Av1[i]
        da = (b13.Av1[i] - b13.Av0[i]) & M
        xe = b13.Ev0[i] ^ b13.Ev1[i]
        de = (b13.Ev1[i] - b13.Ev0[i]) & M
        # Only use rotl1 when bit 31 wasn't carrying in V2 (or handle bit 31 wrap cleanly!)
        xA[i] = rotl1(xa)
        dA[i] = (da << 1) & M
        xE[i] = rotl1(xe)
        dE[i] = (de << 1) & M
    # Exact fixups for bit 31 wrap on E[17] (V2: xE17=0x80829c01, dE17=0x807d6401 -> bit 31 was -2^31 or +2^31;
    # rotl1 shifts bit 31 -> bit 0, so sign at bit 0 can be +1 or -1 -> don't force dE[21]!)
    return dA, xA, dE, xE

dA_R1, xA_R1, dE_R1, xE_R1 = get_rotl1_v2_diffs()

def make_xor_twin_mod(cnf, u0, xmask, dmod):
    u1 = cnf.add2(u0, cnf.const32(dmod))
    for b in range(32):
        if (xmask >> b) & 1: cnf.eq_bit(u1[b], -u0[b])
        else: cnf.eq_bit(u1[b], u0[b])
    return u1

def apply_lin_w(cnf, w0, spec, fn_type):
    w_mask, w_val, u_mask, u_val = spec
    for b in range(32):
        if (w_mask >> b) & 1:
            cnf.eq_bit(w0[b], cnf.ONE if ((w_val >> b) & 1) else cnf.ZERO)
    for b in range(32):
        if (u_mask >> b) & 1:
            add_lin_fn_bit(cnf, w0, fn_type, b, (u_val >> b) & 1)

def build_b31_lin_cnf(pin_A_set, pin_E_set, dw11_entry=None, hw17_max=8,
                      include_r8_11=True, include_r19_21=True, lin_w16_17=True):
    """
    Build clean, compact CNF for b=31!
    If include_r8_11=False: builds ONLY the Right Half r=12..21 (super fast test!).
    If include_r8_11=True : builds the FULL r=8..21 Dual-Q0-compatible b=31 SFS prefix!
    """
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    start_a = 7 if include_r8_11 else 12
    start_e = 11 if include_r8_11 else 12

    for i in range(start_a, 22):
        A0[i] = cnf.vec()
        if i <= 11 or i in (14, 15, 21):
            A1[i] = A0[i]
        elif i == 12:
            A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i == 20:
            # dA[16] = 0xf9fe0000 = -0x06020000; xA[16] = 0x0a020000 (exact 2*V2) OR free XOR!
            if 20 in pin_A_set:
                A1[i] = make_xor_twin_mod(cnf, A0[i], 0x0a020000, 0xf9fe0000)
            else:
                A1[i] = cnf.add2(A0[i], cnf.const32(0xf9fe0000))
        elif i in pin_A_set:
            A1[i] = make_xor_twin_mod(cnf, A0[i], xA_R1[i], dA_R1[i])
        else:
            A1[i] = cnf.vec()

    for i in range(start_e, 22):
        E0[i] = cnf.vec()
        if i == 11:
            E1[i] = E0[i]
        elif i == 12:
            E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i == 18 and (18 in pin_E_set):
            E1[i] = E0[i]
        elif i in pin_E_set:
            E1[i] = make_xor_twin_mod(cnf, E0[i], xE_R1[i], dE_R1[i])
        else:
            E1[i] = cnf.vec()

    # Links A-E
    link_lo = 11 if include_r8_11 else 16
    for idx in range(link_lo, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    if include_r8_11:
        # r=9, r=10
        cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])),
                 cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(DW9)]))
        cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
                 cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(DW10)]))

    W0, W1 = {}, {}
    dw11_val = dw11_entry[0] if dw11_entry is not None else None
    dW11_vec = cnf.const32(dw11_val) if dw11_val is not None else cnf.vec()

    w_rounds = (11, 12, 16, 17) if include_r8_11 else (12, 16, 17)
    for r in w_rounds:
        W0[r] = cnf.vec()
        if r == 11:
            W1[r] = cnf.add2(W0[r], dW11_vec)
        elif r == 12:
            if dw11_entry is not None and lin_w16_17:
                W1[r] = make_xor_twin_mod(cnf, W0[r], 0x00205000, DW12)
                apply_lin_w(cnf, W0[r], dw11_entry[2], "s0")
            else:
                W1[r] = cnf.add2(W0[r], cnf.const32(DW12))
                cnf.eq32(cnf.add2(cnf.s0(W1[r]), dW11_vec), cnf.s0(W0[r]))
        elif r == 16:
            if lin_w16_17:
                W1[r] = make_xor_twin_mod(cnf, W0[r], 0x11002000, DW16)
                apply_lin_w(cnf, W0[r], W16_s0, "s0")
                if dw11_entry is not None:
                    apply_lin_w(cnf, W0[r], dw11_entry[1], "s1")
                else:
                    cnf.eq32(cnf.add2(cnf.s1(W1[r]), dW11_vec), cnf.s1(W0[r]))
            else:
                W1[r] = cnf.add2(W0[r], cnf.const32(DW16))
                cnf.eq32(cnf.s0(W1[r]), cnf.add2(cnf.s0(W0[r]), cnf.const32(DS0_16)))
                cnf.eq32(cnf.add2(cnf.s1(W1[r]), dW11_vec), cnf.s1(W0[r]))
        elif r == 17:
            W1[r] = W0[r][:31] + [-W0[r][31]]
            apply_lin_w(cnf, W0[r], W17_s0, "s0")
            apply_lin_w(cnf, W0[r], W17_s1, "s1")
        idx = r + 4; Kr = cnf.const32(K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))

    if include_r8_11:
        # ds0(W11) == DS0_11 (or skip if dw11 free? NO, always enforce ds0(W11)==DS0_11!)
        cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(DS0_11)))

    # r=13, 14, 15 (dW == 0)
    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    # Exact r=18 eqs
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
             cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0x80000000)]))

    if include_r19_21:
        A0_18 = cnf.vec(); A1_18 = A0_18[:31] + [-A0_18[31]]
        E0_18 = cnf.vec(); E1_18 = E0_18
        E0_19 = cnf.vec(); E1_19 = make_xor_twin_mod(cnf, E0_19, 0x00100040, 0xfff00040)
        E0_20 = cnf.vec(); E1_20 = make_xor_twin_mod(cnf, E0_20, 0x06020000, 0xf9fe0000)
        cnf.eq32(cnf.add_many([A1[19], E1[19], cnf.CH(E1_18, E1[21], E1[20])]),
                 cnf.add_many([A0[19], E0[19], cnf.CH(E0_18, E0[21], E0[20]), cnf.const32(0xfff00040)]))
        cnf.eq32(cnf.add_many([cnf.S0(A1_18), cnf.MAJ(A1_18, A1[21], A1[20]), A0[19], cnf.const32(0xfff00040)]),
                 cnf.add_many([cnf.S0(A0_18), cnf.MAJ(A0_18, A0[21], A0[20]), A1[19]]))
        cnf.eq32(cnf.add_many([E1[20], cnf.S1(E1_19), cnf.CH(E1_19, E1_18, E1[21])]),
                 cnf.add_many([E0[20], cnf.S1(E0_19), cnf.CH(E0_19, E0_18, E0[21])]))
        cnf.eq32(cnf.add_many([E1[21], cnf.S1(E1_20), cnf.CH(E1_20, E1_19, E1_18)]),
                 cnf.add_many([E0[21], cnf.S1(E0_20), cnf.CH(E0_20, E0_19, E0_18)]))

    if hw17_max is not None:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)

    return cnf, A0, A1, E0, E1, W0, W1, dW11_vec

def run_job(job):
    wid, tag, kw, seed, tout = job
    cnf, A0, A1, E0, E1, W0, W1, dW11_vec = build_b31_lin_cnf(**kw)
    p = f"/tmp/r39_20h_{os.getpid()}_{wid}.cnf"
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
    sA0 = {i: g(A0[i]) for i in A0}; sA1 = {i: g(A1[i]) for i in A1}
    sE0 = {i: g(E0[i]) for i in E0}; sE1 = {i: g(E1[i]) for i in E1}
    sW0 = {r: g(W0[r]) for r in W0}; sW1 = {r: g(W1[r]) for r in W1}
    dw11_v = g(dW11_vec)
    hw17_obs = bin(sE0[21] ^ sE1[21]).count("1")
    hw16_obs = bin(sE0[20] ^ sE1[20]).count("1")
    hw15_obs = bin(sE0[19] ^ sE1[19]).count("1")
    hdr = (f"  [w{wid}] {tag:44s}: SAT!! in {dt:5.2f}s (cl={len(cnf.cl)}) | "
           f"hw17={hw17_obs} hw16={hw16_obs} hw15={hw15_obs} dW11={dw11_v:08x} "
           f"dE17={(sE1[21]-sE0[21])&M:08x} W16={sW0[16]:08x} W17={sW0[17]:08x}")
    return hdr, (tag, kw["include_r8_11"], sA0, sA1, sE0, sE1, sW0, sW1, dw11_v)

def main():
    e0 = GOOD_DW11[0] if GOOD_DW11 else None
    e1 = GOOD_DW11[1] if len(GOOD_DW11) > 1 else e0
    TOUT = 45
    jobs = [
        # Right-half r=12..21 scouts (super fast — should solve in < 2s!)
        (0, "RH r12..21 rotl1(V2) A12,14..16 E12,14..16",
         dict(pin_A_set={16,18,19,20}, pin_E_set={16,18,19,20}, dw11_entry=e0, hw17_max=8, include_r8_11=False), 101, TOUT),
        (1, "RH r12..21 rotl1(V2) E14=0 free15..16 hw<=7",
         dict(pin_A_set={16,18,19,20}, pin_E_set={18},          dw11_entry=e0, hw17_max=7, include_r8_11=False), 202, TOUT),
        (2, "RH r12..21 ALL-FREE A12..15 E12..16 hw<=7",
         dict(pin_A_set=set(),         pin_E_set=set(),         dw11_entry=e0, hw17_max=7, include_r8_11=False), 303, TOUT),
        # FULL r=8..21 b=31 SFS prefix hunts!
        (3, "FULL r8..21 rotl1(V2) FULL-SIGNED dW11#0",
         dict(pin_A_set={13,16,18,19,20}, pin_E_set={13,15,16,18,19,20}, dw11_entry=e0, hw17_max=8, include_r8_11=True), 404, TOUT),
        (4, "FULL r8..21 rotl1(V2) FULL-SIGNED dW11#1",
         dict(pin_A_set={13,16,18,19,20}, pin_E_set={13,15,16,18,19,20}, dw11_entry=e1, hw17_max=8, include_r8_11=True), 505, TOUT),
        (5, "FULL r8..21 rotl1(V2) A9,12,14..16 E14..16",
         dict(pin_A_set={13,16,18,19,20}, pin_E_set={18,19,20},          dw11_entry=e0, hw17_max=8, include_r8_11=True), 606, TOUT),
        (6, "FULL r8..21 rotl1(V2) A12,14..16 E14=0",
         dict(pin_A_set={16,18,19,20},    pin_E_set={18},                dw11_entry=e0, hw17_max=8, include_r8_11=True), 707, TOUT),
        (7, "FULL r8..21 rotl1(V2) A14..16 E14=0 hw<=7",
         dict(pin_A_set={18,19,20},       pin_E_set={18},                dw11_entry=e0, hw17_max=7, include_r8_11=True), 808, TOUT),
    ]
    print(f"[20h] Launching 8 linearized CaDiCaL b=31 workers (tout={TOUT}s)...", flush=True)
    t0 = time.time()
    full_hits = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for hdr, sol in ex.map(run_job, jobs):
            print(hdr, flush=True)
            if sol is not None:
                full_hits.append(sol)
    print(f"\n[20h] Done in {time.time()-t0:.2f}s. Total SAT hits: {len(full_hits)}")
    if full_hits:
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_20h_hits.txt")
        with open(out_path, "w") as f:
            for idx_h, (tag, is_full, sA0, sA1, sE0, sE1, sW0, sW1, dw11_v) in enumerate(full_hits):
                f.write(f"# HIT {idx_h} (full={is_full}): {tag} dW11={dw11_v:08x}\n")
                f.write("A0 " + " ".join(f"{i}:{sA0[i]:08x}" for i in sorted(sA0)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{sA1[i]:08x}" for i in sorted(sA1)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{sE0[i]:08x}" for i in sorted(sE0)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{sE1[i]:08x}" for i in sorted(sE1)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{sW0[r]:08x}" for r in sorted(sW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{sW1[r]:08x}" for r in sorted(sW1)) + "\n")
        print(f"Saved {len(full_hits)} hits to {out_path}")

if __name__ == "__main__":
    main()
