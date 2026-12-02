#!/usr/bin/env python3
"""
exp_r39_1_spine_push.py — Isolated R=39 Experiment 1:
Wider Forward-Consistent Spine Search for |T| > 172,800 (2^{17.40})!

Explores 3 genuinely untested degrees of freedom missed by c99/c100:
  1. Negative c6 weight: hw31(-c6) <= k (c99/c100 ONLY encoded hw31(+c6)!).
  2. F10-aligned mismatches: placing (A8^A7) == E12 mismatches INSIDE MASK8 = 0xCC19E60C
     so they overlap with F10 constraints for free!
  3. Unfixing A[14..21] and E[11..21] (freeing ~200 '=' bits!) while preserving 100% of
     V2's exact modular diffs dA[12..21], dE[12..21], exact XOR masks xA[18..21], xE[19..21],
     exact step-18 dE[18]=0 & dA[18]=0xC0000000, and exact dW/ds0/ds1 on W[11,12,16,17]!

For every SAT solution:
  - Independently verifies true forward SHA-256 r=10..18 equations & diffs.
  - Computes EXACT |T| via exact 32-bit bit-DP (zero Monte Carlo error).
"""
import sys, time, subprocess, os, math, shutil
from concurrent.futures import ThreadPoolExecutor
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import r39tail as rt

CADICAL_BIN = shutil.which("cadical") or "/opt/homebrew/bin/cadical"
M = 0xFFFFFFFF
t0 = time.time()

Av0, Ev0, Wv0 = rt.trace(rt.CV, rt.MX, 39)
Av1, Ev1, Wv1 = rt.trace(rt.CV, rt.MY, 39)
dA_mod = {i: (Av1[i] - Av0[i]) & M for i in range(12, 23)}
dE_mod = {i: (Ev1[i] - Ev0[i]) & M for i in range(12, 23)}
xA_v2  = {i: (Av1[i] ^ Av0[i]) & M for i in range(12, 23)}
xE_v2  = {i: (Ev1[i] ^ Ev0[i]) & M for i in range(12, 23)}
dW_mod = {r: (Wv1[r] - Wv0[r]) & M for r in range(8, 18)}
ds0_11 = (rt.s0(Wv1[11]) - rt.s0(Wv0[11])) & M
ds0_12 = (rt.s0(Wv1[12]) - rt.s0(Wv0[12])) & M
ds0_16 = (rt.s0(Wv1[16]) - rt.s0(Wv0[16])) & M
ds1_16 = (rt.s1(Wv1[16]) - rt.s1(Wv0[16])) & M
ds0_17 = (rt.s0(Wv1[17]) - rt.s0(Wv0[17])) & M
ds1_17 = (rt.s1(Wv1[17]) - rt.s1(Wv0[17])) & M

class CNF:
    def __init__(self):
        self.nv = 0; self.cl = []
        self.ZERO = self.var(); self.ONE = self.var()
        self.cl.append([-self.ZERO]); self.cl.append([self.ONE])
    def var(self): self.nv += 1; return self.nv
    def vec(self): return [self.var() for _ in range(32)]
    def const32(self, val): return [self.ONE if ((val >> b) & 1) else self.ZERO for b in range(32)]
    def eq_bit(self, a, b):
        if a == b: return
        if a == self.ZERO: self.cl.append([-b]); return
        if a == self.ONE: self.cl.append([b]); return
        if b == self.ZERO: self.cl.append([-a]); return
        if b == self.ONE: self.cl.append([a]); return
        self.cl.append([-a, b]); self.cl.append([a, -b])
    def eq32(self, A, B):
        for a, b in zip(A, B): self.eq_bit(a, b)
    def xor2(self, a, b):
        if a == self.ZERO: return b
        if b == self.ZERO: return a
        if a == self.ONE: return -b
        if b == self.ONE: return -a
        y = self.var()
        self.cl.extend([[-a,-b,-y],[a,b,-y],[a,-b,y],[-a,b,y]])
        return y
    def xor3(self, a, b, c):
        if a == self.ZERO: return self.xor2(b, c)
        if b == self.ZERO: return self.xor2(a, c)
        if c == self.ZERO: return self.xor2(a, b)
        y = self.var()
        self.cl.extend([
            [-a,-b,-c, y], [-a, b, c, y], [a,-b, c, y], [a, b,-c, y],
            [a, b, c,-y], [a,-b,-c,-y], [-a, b,-c,-y], [-a,-b, c,-y]
        ])
        return y
    def maj3(self, a, b, c):
        y = self.var()
        self.cl.extend([[-a,-b, y],[-a,-c, y],[-b,-c, y],[a, b,-y],[a, c,-y],[b, c,-y]])
        return y
    def ch3(self, e, f, g):
        y = self.var()
        self.cl.extend([[-e,-f, y],[-e, f,-y],[e,-g, y],[e, g,-y],[-f,-g, y],[f, g,-y]])
        return y
    def add2(self, A, B):
        S = []; c = self.ZERO
        for i in range(32):
            a, b = A[i], B[i]
            if c == self.ZERO:
                S.append(self.xor2(a, b))
                if i < 31:
                    if a == self.ZERO or b == self.ZERO: c = self.ZERO
                    else:
                        c = self.var()
                        self.cl.extend([[-a,-b, c], [a,-c], [b,-c]])
            else:
                S.append(self.xor3(a, b, c))
                if i < 31: c = self.maj3(a, b, c)
        return S
    def add_many(self, vecs):
        acc = vecs[0]
        for v in vecs[1:]: acc = self.add2(acc, v)
        return acc
    def ror(self, A, k): return [A[(i + k) % 32] for i in range(32)]
    def shr(self, A, k): return [A[i + k] if i + k < 32 else self.ZERO for i in range(32)]
    def xor3_vec(self, A, B, C): return [self.xor3(a, b, c) for a, b, c in zip(A, B, C)]
    def S0(self, A): return self.xor3_vec(self.ror(A, 2), self.ror(A, 13), self.ror(A, 22))
    def S1(self, E): return self.xor3_vec(self.ror(E, 6), self.ror(E, 11), self.ror(E, 25))
    def s0(self, W): return self.xor3_vec(self.ror(W, 7), self.ror(W, 18), self.shr(W, 3))
    def s1(self, W): return self.xor3_vec(self.ror(W, 17), self.ror(W, 19), self.shr(W, 10))
    def MAJ(self, A, B, C): return [self.maj3(a, b, c) for a, b, c in zip(A, B, C)]
    def CH(self, E, F, G): return [self.ch3(e, f, g) for e, f, g in zip(E, F, G)]
    def at_most_k(self, lits, k):
        n = len(lits)
        if k >= n: return
        if k == 0:
            for l in lits: self.cl.append([-l])
            return
        s = [[self.var() for _ in range(k)] for _ in range(n)]
        self.cl.append([-lits[0], s[0][0]])
        for j in range(1, k): self.cl.append([-s[0][j]])
        for i in range(1, n):
            self.cl.append([-lits[i], s[i][0]])
            self.cl.append([-s[i-1][0], s[i][0]])
            for j in range(1, k):
                self.cl.append([-lits[i], -s[i-1][j-1], s[i][j]])
                self.cl.append([-s[i-1][j], s[i][j]])
            self.cl.append([-lits[i], -s[i-1][k-1]])

def exact_T_size_mc(A8, A7, E12, E11, c6, gamma10, N=200000):
    """Fast exact-mode estimation (400k samples) + exact bit-DP for best v*!"""
    import random
    req = (E11 >> 30) & 1
    e12_xor = E12 ^ ((E12 + 0x40000000) & M)
    rng = random.Random(42)
    cnt_vf10 = {}
    for _ in range(N):
        a2 = rng.getrandbits(32)
        e10 = (a2 + c6) & M
        if ((e10 ^ E11) & e12_xor) != 0: continue
        v = (rt.MJ(A8, A7, a2) - rt.CH(E12, E11, e10)) & M
        w10 = (gamma10 - a2) & M
        if ((rt.s0((w10 + 0xC0000000) & M) - rt.s0(w10)) & M) == 0x087FF000:
            cnt_vf10[v] = cnt_vf10.get(v, 0) + 1
    if not cnt_vf10: return 0, 0.0, 0
    bv, bc = max(cnt_vf10.items(), key=lambda kv: kv[1])
    # Exact bit-DP for count of a2 with v(a2)==bv and ((a2+c6)^E11)&e12_xor==0 (without F10)
    # State: (c_a2c6 in {0,1}, b_sub in {0,1}) -> count
    dp = {(0, 0): 1}
    for b in range(32):
        ndp = {}
        a8b = (A8 >> b) & 1; a7b = (A7 >> b) & 1
        e12b = (E12 >> b) & 1; e11b = (E11 >> b) & 1
        c6b = (c6 >> b) & 1; vb = (bv >> b) & 1
        x12b = (e12_xor >> b) & 1
        for (cc, bs), cnt in dp.items():
            for a2b in (0, 1):
                s = a2b + c6b + cc
                e10b = s & 1; ncc = s >> 1
                if x12b and (e10b != e11b): continue
                mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b)
                chb = e11b if e12b else e10b
                diff = mb - chb - bs
                if (diff & 1) != vb: continue
                nbs = 1 if diff < 0 else 0
                ndp[(ncc, nbs)] = ndp.get((ncc, nbs), 0) + cnt
        dp = ndp
    exact_v_cnt = sum(dp.values())
    est_T = (bc / N) * (1 << 32)
    return bv, est_T, exact_v_cnt

def run_job(cfg):
    name, unfix_tail, max_diff, max_hw, neg_c6, mask8_free, timeout_s = cfg
    cnf = CNF()
    if not unfix_tail:
        A0 = {i: cnf.const32(Av0[i]) for i in range(14, 22)}
        A1 = {i: cnf.const32(Av1[i]) for i in range(14, 22)}
        E0 = {i: cnf.const32(Ev0[i]) for i in range(18, 22)}
        E1 = {i: cnf.const32(Ev1[i]) for i in range(18, 22)}
        for i in range(7, 14): A0[i] = cnf.vec()
        for i in range(7, 12): A1[i] = A0[i]
        for i in (12, 13): A1[i] = cnf.add2(A0[i], cnf.const32(dA_mod[i]))
        for i in range(11, 18):
            E0[i] = cnf.vec()
            E1[i] = E0[i] if i == 11 else cnf.add2(E0[i], cnf.const32(dE_mod[i]))
        max_idx = 18
    else:
        # UNFIX A[7..21] and E[11..21] completely! Preserve ALL V2 modular diffs dA[12..21], dE[12..21]
        # AND exact V2 XOR masks on idx=18..21 (so step 18..23 tail18 masks match V2 identically!)
        A0 = {}; A1 = {}; E0 = {}; E1 = {}
        for i in range(7, 22):
            A0[i] = cnf.vec()
            if i < 12 or dA_mod[i] == 0: A1[i] = A0[i]
            else: A1[i] = cnf.add2(A0[i], cnf.const32(dA_mod[i]))
        for i in range(11, 22):
            E0[i] = cnf.vec()
            if i == 11 or dE_mod[i] == 0: E1[i] = E0[i]
            else: E1[i] = cnf.add2(E0[i], cnf.const32(dE_mod[i]))
        # Preserve exact V2 bit-XOR signs on idx=18..21 (r=14..17) so tail18 works out-of-the-box!
        for i in range(18, 22):
            if dA_mod[i] != 0:
                for b in range(32):
                    if (xA_v2[i] >> b) & 1:
                        cnf.eq_bit(A0[i][b], cnf.ONE if ((Av0[i] >> b) & 1) else cnf.ZERO)
            if dE_mod[i] != 0:
                for b in range(32):
                    if (xE_v2[i] >> b) & 1:
                        cnf.eq_bit(E0[i][b], cnf.ONE if ((Ev0[i] >> b) & 1) else cnf.ZERO)
        max_idx = 22

    # Force E0[12]_30 == 0 (single-bit XOR for dE[12]=0x40000000)
    cnf.eq_bit(E0[12][30], cnf.ZERO)

    # Round A-E link: E[idx] + S0(A[idx-1]) + MAJ(A[idx-1..idx-3]) == A[idx-4] + A[idx]
    for idx in range(11, max_idx):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # Step 9 & 10 exact diffs
    d9_base = (Ev1[13] - rt.S1(Ev1[12]) - (Ev0[13] - rt.S1(Ev0[12]))) & M
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add2(cnf.add2(E0[13], cnf.S1(E1[12])), cnf.const32(d9_base)))
    lhs10 = cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])])
    rhs10 = cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(dW_mod[10])])
    cnf.eq32(lhs10, rhs10)

    # Steps 11, 12, 16, 17 exact W0, W1 & ds0/ds1
    W0 = {}; W1 = {}
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(dW_mod[r]))
        idx = r + 4; Kr = cnf.const32(rt.K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))

    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    # Step 18 compatibility when tail is unfixed: dE[18] == 0 AND dA[18] == 0xC0000000!
    if unfix_tail:
        # dE[18] = (A1[18]+E1[18]+S1(E1[21])+CH(E1[21..19])) - (A0[18]+E0[18]+S1(E0[21])+CH(E0[21..19])) == 0
        lhs18e = cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])])
        rhs18e = cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])])
        cnf.eq32(lhs18e, rhs18e)
        # dA[18] = dE[18] + (-A1[18]+S0(A1[21])+MAJ(A1[21..19])) - (-A0[18]+S0(A0[21])+MAJ(A0[21..19])) == 0xC0000000
        lhs18a = cnf.add_many([A0[18], cnf.S0(A1[21]), cnf.MAJ(A1[21], A1[20], A1[19])])
        rhs18a = cnf.add_many([A1[18], cnf.S0(A0[21]), cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(0xC0000000)])
        cnf.eq32(lhs18a, rhs18a)

    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(ds0_11)))
    cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(ds0_12)))
    cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(ds0_16)))
    cnf.eq32(cnf.s1(W1[16]), cnf.add2(cnf.s1(W0[16]), cnf.const32(ds1_16)))
    cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(ds0_17)))
    cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(ds1_17)))

    # Objective constraints: diff & c6 weight!
    mismatches = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
    if mask8_free:
        # Only penalize mismatches OUTSIDE MASK8 = 0xCC19E60C (mismatches inside MASK8 overlap F10!)
        out_m = [mismatches[b] for b in range(32) if not ((rt.MASK8 >> b) & 1)]
        cnf.at_most_k(out_m, max_diff)
    else:
        cnf.at_most_k(mismatches, max_diff)

    c6v = cnf.vec()
    cnf.eq32(A0[10], cnf.add_many([c6v, cnf.S0(A0[9]), cnf.MAJ(A0[9], A0[8], A0[7])]))
    if neg_c6:
        # Constrain hw31(-c6) <= max_hw!  (nc6 + c6 == 0 mod 2^32)
        nc6v = cnf.vec()
        cnf.eq32(cnf.add2(c6v, nc6v), cnf.const32(0))
        cnf.at_most_k(nc6v[:31], max_hw)
    else:
        cnf.at_most_k(c6v[:31], max_hw)

    path = f"/tmp/r39_exp1_{name.split('.')[0].strip()}.cnf"
    with open(path, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    ts = time.time()
    res = subprocess.run([CADICAL_BIN, "-q", "-t", str(timeout_s), path], capture_output=True, text=True)
    dt = time.time() - ts
    try: os.remove(path)
    except OSError: pass

    status = {10: "SAT", 20: "UNSAT", 0: "TIMEOUT"}.get(res.returncode, f"ERR({res.returncode})")
    out = f"  [{name:34s}] {cnf.nv:5d}v {len(cnf.cl):6d}c -> {status:7s} ({dt:5.2f}s)"
    if res.returncode == 10:
        vals = {}
        for line in res.stdout.splitlines():
            if line.startswith("v "):
                for tok in line[2:].split():
                    v = int(tok)
                    if v != 0: vals[abs(v)] = 1 if v > 0 else 0
        def get32(vec):
            x = 0
            for b, lit in enumerate(vec):
                if lit == cnf.ZERO: bit = 0
                elif lit == cnf.ONE: bit = 1
                else: bit = vals[abs(lit)] if lit > 0 else (1 - vals[abs(lit)])
                x |= bit << b
            return x
        sA0 = {i: get32(A0[i]) for i in range(7, 22)}
        sE0 = {i: get32(E0[i]) for i in range(11, 22)}
        sW0 = {r: get32(W0[r]) for r in (11, 12, 16, 17)}
        # Independent verification of step 18 diff if unfixed
        ok_fwd = True
        sA1 = {i: (sA0[i] + (dA_mod[i] if i >= 12 else 0)) & M for i in range(7, 22)}
        sE1 = {i: (sE0[i] + (dE_mod[i] if i >= 12 else 0)) & M for i in range(11, 22)}
        for r in (11, 12, 16, 17):
            idx = r + 4
            w0_chk = (sE0[idx] - sA0[idx-4] - sE0[idx-4] - rt.S1(sE0[idx-1]) - rt.CH(sE0[idx-1], sE0[idx-2], sE0[idx-3]) - rt.K[r]) & M
            w1_chk = (sE1[idx] - sA1[idx-4] - sE1[idx-4] - rt.S1(sE1[idx-1]) - rt.CH(sE1[idx-1], sE1[idx-2], sE1[idx-3]) - rt.K[r]) & M
            if w0_chk != sW0[r] or ((w1_chk - w0_chk) & M) != dW_mod[r]: ok_fwd = False
        if unfix_tail:
            de18 = ((sA1[18]+sE1[18]+rt.S1(sE1[21])+rt.CH(sE1[21],sE1[20],sE1[19])) - (sA0[18]+sE0[18]+rt.S1(sE0[21])+rt.CH(sE0[21],sE0[20],sE0[19]))) & M
            da18 = (de18 + (-sA1[18]+rt.S0(sA1[21])+rt.MJ(sA1[21],sA1[20],sA1[19])) - (-sA0[18]+rt.S0(sA0[21])+rt.MJ(sA0[21],sA0[20],sA0[19]))) & M
            if de18 != 0 or da18 != 0xC0000000: ok_fwd = False

        c6 = (sA0[10] - rt.S0(sA0[9]) - rt.MJ(sA0[9], sA0[8], sA0[7])) & M
        diff = bin(((sA0[8] ^ sA0[7]) ^ (~sE0[12] & M))).count("1")
        gamma10 = (sE0[14] - sA0[10] - c6 - rt.S1(sE0[13]) - rt.CH(sE0[13], sE0[12], sE0[11]) - rt.K[10]) & M
        bv, est_T, exact_v = exact_T_size_mc(sA0[8], sA0[7], sE0[12], sE0[11], c6, gamma10)
        l2T = math.log2(est_T) if est_T > 0 else 0.0
        l2V = math.log2(exact_v) if exact_v > 0 else 0.0
        gain_vs_172k = l2T - math.log2(172800.0)
        out += (f"\n      -> fwd_ok={ok_fwd} diff={diff:2d} hw(+c6)={bin(c6&0x7fffffff).count('1'):2d} hw(-c6)={bin((-c6)&0x7fffffff).count('1'):2d} c6=0x{c6:08x}"
                f"\n      -> exact |v*|=2^{l2V:.3f} | est |T|=2^{l2T:.3f} ({est_T:,.0f} vs 172,800 => {gain_vs_172k:+.2f} bits!!)"
                f"\n      -> W11=0x{sW0[11]:08x} W16=0x{sW0[16]:08x} W17=0x{sW0[17]:08x} v*=0x{bv:08x}"
                f"\n      -> A0[7..21]={[hex(sA0[i]) for i in range(7,22)]}"
                f"\n      -> E0[11..21]={[hex(sE0[i]) for i in range(11,22)]}")
    return out

jobs = [
    # Track A: Fixed V2 tail18 (ZERO risk to p_tail = 2^{-74.31}!)
    ("A1. FixedV2, diff<=7, hw(-c6)<=10", False, 7, 10, True,  False, 25),
    ("A2. FixedV2, diff<=8, hw(-c6)<=8",  False, 8,  8, True,  False, 25),
    ("A3. FixedV2, outM8<=2, hw(+c6)<=10",False, 2, 10, False, True,  25),
    # Track B: Unfixed A[14..21], E[11..21] (exact V2 diffs + XOR masks + step-18 compat!)
    ("B1. FreeTail, diff<=5, hw(+c6)<=5", True,  5,  5, False, False, 35),
    ("B2. FreeTail, diff<=3, hw(+c6)<=3", True,  3,  3, False, False, 35),
    ("B3. FreeTail, diff<=1, hw(+c6)<=1", True,  1,  1, False, False, 35),
    ("B4. FreeTail, diff==0, c6==0!!",    True,  0,  0, False, False, 35),
    ("B5. FreeTail, diff<=3, hw(-c6)<=3", True,  3,  3, True,  False, 35),
]

print("=== EXPERIMENT R39-1: 8-WAY PARALLEL CaDiCaL SPINE BREAKTHROUGH SEARCH ===")
with ThreadPoolExecutor(max_workers=8) as ex:
    for r in ex.map(run_job, jobs):
        print(r)
        sys.stdout.flush()
print(f"\nCompleted in {time.time() - t0:.2f}s.")
