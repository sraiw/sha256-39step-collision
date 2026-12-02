#!/usr/bin/env python3
"""
exp_r39_1d_freeE_breakthrough.py — BREAKTHROUGH ARCHITECTURE:
Keep A0[18..21], A1[18..21] = EXACT V2 (so T2 at steps 18..21 & dA[18]=-2^30 are 100% CONSTANT!),
while FREEING the 116 '=' bits of E0[18..21] (which breaks the A[idx-4] back-propagation lock
and frees ALL 116 bits of A[14..17]!) + FREE intermediate diffs on idx=13..17!

Preserves:
  - Exact A0[18..21], A1[18..21] = V2
  - Exact dE[18..21] & xE[18..21] = V2
  - Exact step-18 dE[18] == 0 and dA[18] == 0xC0000000
  - Exact Table 23 dW[9..17] and ds0/ds1 on W[11, 12, 16, 17]
  - Exact E0[12]_30 == 0 (single-bit XOR for dE[12] = 0x40000000)

Any SAT solution is 100% compatible with our Dual-Q0 R=39 attack & c101 SMC tail verifier!
"""
import sys, time, subprocess, os, math, shutil, random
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

def exact_T_eval(A8, A7, E12, E11, c6, gamma10, N=300000):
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
    dp = {(0, 0): 1}
    for b in range(32):
        ndp = {}
        a8b = (A8 >> b) & 1; a7b = (A7 >> b) & 1
        e12b = (E12 >> b) & 1; e11b = (E11 >> b) & 1
        c6b = (c6 >> b) & 1; vb = (bv >> b) & 1; x12b = (e12_xor >> b) & 1
        for (cc, bs), cnt in dp.items():
            for a2b in (0, 1):
                s = a2b + c6b + cc; e10b = s & 1; ncc = s >> 1
                if x12b and (e10b != e11b): continue
                mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b)
                chb = e11b if e12b else e10b
                diff = mb - chb - bs
                if (diff & 1) != vb: continue
                ndp[(ncc, 1 if diff < 0 else 0)] = ndp.get((ncc, 1 if diff < 0 else 0), 0) + cnt
        dp = ndp
    return bv, (bc / N) * (1 << 32), sum(dp.values())

def run_job(cfg):
    name, free_e_hi, free_mid_diff, max_diff, max_hw, timeout_s = cfg
    # free_e_hi: E[18..free_e_hi] are free (keeping dE, xE = V2); E[free_e_hi+1..21] = V2!
    cnf = CNF()
    A0 = {}; A1 = {}; E0 = {}; E1 = {}
    for i in range(7, 12):
        A0[i] = cnf.vec(); A1[i] = A0[i]
    A0[12] = cnf.vec(); A1[12] = cnf.add2(A0[12], cnf.const32(0x40000000))
    E0[11] = cnf.vec(); E1[11] = E0[11]
    E0[12] = cnf.vec(); E1[12] = cnf.add2(E0[12], cnf.const32(0x40000000))
    cnf.eq_bit(E0[12][30], cnf.ZERO)

    # A0[18..21], A1[18..21] ALWAYS FIXED TO V2!
    for i in range(18, 22):
        A0[i] = cnf.const32(Av0[i]); A1[i] = cnf.const32(Av1[i])

    # E0[18..21]: free up to free_e_hi (keeping exact V2 dE & xE!), fixed above!
    for i in range(18, 22):
        if i <= free_e_hi:
            E0[i] = cnf.vec()
            E1[i] = E0[i] if dE_mod[i] == 0 else cnf.add2(E0[i], cnf.const32(dE_mod[i]))
            if dE_mod[i] != 0:
                for b in range(32):
                    if (xE_v2[i] >> b) & 1:
                        cnf.eq_bit(E0[i][b], cnf.ONE if ((Ev0[i] >> b) & 1) else cnf.ZERO)
        else:
            E0[i] = cnf.const32(Ev0[i]); E1[i] = cnf.const32(Ev1[i])

    # Middle idx=13..17: either exact V2 diffs or completely FREE diffs!
    for i in range(13, 18):
        A0[i] = cnf.vec(); E0[i] = cnf.vec()
        if free_mid_diff:
            A1[i] = cnf.vec(); E1[i] = cnf.vec()
        else:
            A1[i] = A0[i] if dA_mod[i] == 0 else cnf.add2(A0[i], cnf.const32(dA_mod[i]))
            E1[i] = E0[i] if dE_mod[i] == 0 else cnf.add2(E0[i], cnf.const32(dE_mod[i]))

    # Exact A-E link for idx = 11..21
    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # Step 9 & 10 exact dW[9], dW[10]
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])),
             cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(dW_mod[9])]))
    lhs10 = cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])])
    rhs10 = cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(dW_mod[10])])
    cnf.eq32(lhs10, rhs10)

    # Steps 11..17 exact W0, W1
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

    # Step 18 exact dE[18] == 0 (dA[18] == 0xC0000000 is AUTOMATIC since A[18..21] == V2!!)
    if free_e_hi >= 19:
        lhs18e = cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])])
        rhs18e = cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])])
        cnf.eq32(lhs18e, rhs18e)

    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(ds0_11)))
    cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(ds0_12)))
    cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(ds0_16)))
    cnf.eq32(cnf.s1(W1[16]), cnf.add2(cnf.s1(W0[16]), cnf.const32(ds1_16)))
    cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(ds0_17)))
    cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(ds1_17)))

    if max_diff is not None:
        mismatches = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
        cnf.at_most_k(mismatches, max_diff)
    if max_hw is not None:
        c6v = cnf.vec()
        cnf.eq32(A0[10], cnf.add_many([c6v, cnf.S0(A0[9]), cnf.MAJ(A0[9], A0[8], A0[7])]))
        cnf.at_most_k(c6v[:31], max_hw)

    path = f"/tmp/r39_exp1d_{name.split('.')[0].strip()}.cnf"
    with open(path, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    ts = time.time()
    res = subprocess.run([CADICAL_BIN, "-q", "-t", str(timeout_s), path], capture_output=True, text=True)
    dt = time.time() - ts
    try: os.remove(path)
    except OSError: pass

    status = {10: "SAT", 20: "UNSAT", 0: "TIMEOUT"}.get(res.returncode, f"ERR({res.returncode})")
    out = f"  [{name:36s}] {cnf.nv:5d}v {len(cnf.cl):6d}c -> {status:7s} ({dt:5.2f}s)"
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
        sA1 = {i: get32(A1[i]) for i in range(7, 22)}
        sE0 = {i: get32(E0[i]) for i in range(11, 22)}
        sE1 = {i: get32(E1[i]) for i in range(11, 22)}
        sW0 = {r: get32(W0[r]) for r in (11, 12, 16, 17)}
        # Independent verification of r=9..18!
        ok_fwd = True
        for idx in range(11, 22):
            for A, E in ((sA0, sE0), (sA1, sE1)):
                t2 = (rt.S0(A[idx-1]) + rt.MJ(A[idx-1], A[idx-2], A[idx-3])) & M
                if ((E[idx] + t2) & M) != ((A[idx-4] + A[idx]) & M): ok_fwd = False
        de18 = ((sA1[18]+sE1[18]+rt.S1(sE1[21])+rt.CH(sE1[21],sE1[20],sE1[19]))
              - (sA0[18]+sE0[18]+rt.S1(sE0[21])+rt.CH(sE0[21],sE0[20],sE0[19]))) & M
        da18 = (de18 + (-sA1[18]+rt.S0(sA1[21])+rt.MJ(sA1[21],sA1[20],sA1[19]))
                     - (-sA0[18]+rt.S0(sA0[21])+rt.MJ(sA0[21],sA0[20],sA0[19]))) & M
        if de18 != 0 or da18 != 0xC0000000: ok_fwd = False
        for r in range(11, 18):
            idx = r + 4
            w0c = (sE0[idx] - sA0[idx-4] - sE0[idx-4] - rt.S1(sE0[idx-1]) - rt.CH(sE0[idx-1], sE0[idx-2], sE0[idx-3]) - rt.K[r]) & M
            w1c = (sE1[idx] - sA1[idx-4] - sE1[idx-4] - rt.S1(sE1[idx-1]) - rt.CH(sE1[idx-1], sE1[idx-2], sE1[idx-3]) - rt.K[r]) & M
            if ((w1c - w0c) & M) != dW_mod[r]: ok_fwd = False

        c6 = (sA0[10] - rt.S0(sA0[9]) - rt.MJ(sA0[9], sA0[8], sA0[7])) & M
        diff = bin(((sA0[8] ^ sA0[7]) ^ (~sE0[12] & M))).count("1")
        gamma10 = (sE0[14] - sA0[10] - c6 - rt.S1(sE0[13]) - rt.CH(sE0[13], sE0[12], sE0[11]) - rt.K[10]) & M
        bv, est_T, exact_v = exact_T_eval(sA0[8], sA0[7], sE0[12], sE0[11], c6, gamma10)
        l2T = math.log2(est_T) if est_T > 0 else 0.0
        l2V = math.log2(exact_v) if exact_v > 0 else 0.0
        gain = l2T - math.log2(172800.0)
        out += (f"\n      -> fwd_ok={ok_fwd} diff={diff:2d} hw(+c6)={bin(c6&0x7fffffff).count('1'):2d} hw(-c6)={bin((-c6)&0x7fffffff).count('1'):2d} c6=0x{c6:08x}"
                f"\n      -> exact |v*|=2^{l2V:.3f} | est |T|=2^{l2T:.3f} ({est_T:,.0f} vs 172,800 => {gain:+.2f} bits!!)"
                f"\n      -> W11=0x{sW0[11]:08x} W12=0x{sW0[12]:08x} W16=0x{sW0[16]:08x} W17=0x{sW0[17]:08x} v*=0x{bv:08x}"
                f"\n      -> A0[7..17]={[hex(sA0[i]) for i in range(7,18)]}"
                f"\n      -> E0[11..21]={[hex(sE0[i]) for i in range(11,22)]}")
    return out

if __name__ == "__main__":
    jobs = [
        ("H1. FreeE18,     V2diff, d<=7 hw<=8", 18, False, 7, 8, 35),
        ("H2. FreeE18,     FreeDf, d<=6 hw<=7", 18, True,  6, 7, 40),
        ("H3. FreeE18..19, V2diff, d<=6 hw<=7", 19, False, 6, 7, 40),
        ("H4. FreeE18..20, V2diff, d<=6 hw<=6", 20, False, 6, 6, 45),
        ("H5. FreeE18..20, V2diff, d<=5 hw<=5", 20, False, 5, 5, 45),
        ("H6. FreeE18..21, V2diff, d<=6 hw<=6", 21, False, 6, 6, 45),
        ("H7. FreeE18..21, V2diff, d<=4 hw<=4", 21, False, 4, 4, 45),
        ("H8. FreeE18..21, FreeDf, d<=5 hw<=5", 21, True,  5, 5, 45),
    ]

    print("=== EXPERIMENT R39-1d: FREE E[18..21] + FIXED A[18..21] BREAKTHROUGH PUSH ===")
    with ThreadPoolExecutor(max_workers=8) as ex:
        for r in ex.map(run_job, jobs):
            print(r)
            sys.stdout.flush()
    print(f"\nCompleted in {time.time() - t0:.2f}s.")
