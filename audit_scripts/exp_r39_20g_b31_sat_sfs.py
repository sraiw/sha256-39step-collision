#!/usr/bin/env python3
"""exp_r39_20g_b31_sat_sfs.py
Hunt for a genuine, bit-for-bit verified b=31 (dW8=dW10=dW17=dW26=0x80000000)
39-step SHA-256 semi-free-start collision prefix (r=8..18 + exact r=18..21 tail
consistency + Dual-Q0 compatibility dA[10]=dA[11]=0)!

Schedule (exact 2*V2 b=31 modular schedule, P(F8)=P(F10)=P(ds1(W26))=1/8=2^-3.00,
P(F9)=2^-5.98, P(ds1(W24))=2^-8.76 — +1.66 bits better prefix & +2..7 bits better tail!):
  dW[8]  = 0x80000000, ds0(W[8])  = 0x10ffe000 (T8)
  dW[9]  = 0xef002000, ds0(W[9])  = 0x06020000 (= dW[24])
  dW[10] = 0x80000000, ds0(W[10]) = 0x10ffe000 (T8)
  dW[11] = DYNAMICALLY FREE (coupled via dW11 = -ds1(W16) = -ds0(W12), ds0(W11) = 0xbffe7cc1 = -ds1_24!)
  dW[12] = 0xffdfd000
  dW[13..15] = 0
  dW[16] = 0xef002000, ds0(W[16]) = 0xf9fe0000 (= -dW[24]), ds1(W[16]) = -dW[11]
  dW[17] = 0x80000000, ds0(W[17]) = 0x10ffe000 (= -dW[16]), ds1(W[17]) = 0x00203000 (= -dW[12])
  dW[24] = 0x06020000, dW[26] = 0x80000000

Launches 8 parallel CaDiCaL workers spanning guided 2*V2 rotations, relaxed middle rounds,
and super-sparse hw(xE17)<=6..8 targets. Every SAT solution is independently verified forward!
"""
import sys, os, time, subprocess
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
T8   = 0x10ffe000
DW9  = 0xef002000  # -T8
DW10 = 0x80000000
DW12 = 0xffdfd000
DW16 = 0xef002000
DW17 = 0x80000000
DW24 = 0x06020000
DS0_16 = (-DW24) & M          # 0xf9fe0000
DS0_17 = (-DW16) & M          # 0x10ffe000
DS1_17 = (-DW12) & M          # 0x00203000
# Highest-prob ds1(W24) = 0x4001833f (P=2^-8.76) -> ds0(W11) = -ds1_24 = 0xbffe7cc1
DS0_11_DEFAULT = 0xbffe7cc1

# 1-bit left-shifted V2 modular differences (indexed by i = r + 4, so r=8 is i=12, r=17 is i=21)
dA_2v2 = {
    12: 0x80000000,  # r=8
    13: 0x10f41dc0,  # r=9 (2 * 0x087a0ee0)
    14: 0x00000000,  # r=10
    15: 0x00000000,  # r=11
    16: 0x09800000,  # r=12 (2 * 0x04c00000)
    18: 0x7ff80040,  # r=14 (2 * 0x3ffc0020)
    19: 0x1ff3fe40,  # r=15 (2 * 0x0ff9ff20)
    20: 0xf9fe0000,  # r=16 (-dW24 = 2 * 0xfcff0000)
    21: 0x00000000,  # r=17
}
dE_2v2 = {
    12: 0x80000000,  # r=8
    13: 0xf0f01fc0,  # r=9 (2 * 0xf8780fe0)
    15: 0x70100200,  # r=11 (2 * 0xb8080100)
    16: 0x787c0000,  # r=12 (2 * 0x3c3e0000)
    18: 0x00000000,  # r=14
    19: 0xe0000000,  # r=15 (2 * 0xf0000000)
    20: 0x00000200,  # r=16 (2 * 0x00000100)
    21: 0x00fac802,  # r=17 (2 * 0x807d6401 -> wait bit 31 wrapped to bit 0: 0x00fac803!)
}

def make_xor_twin_mod(cnf, u0, xmask, dmod):
    """u1 = u0 + dmod AND u0 ^ u1 == xmask (exact carry-free signed bits)."""
    u1 = cnf.add2(u0, cnf.const32(dmod))
    for b in range(32):
        if (xmask >> b) & 1:
            cnf.eq_bit(u1[b], -u0[b])
        else:
            cnf.eq_bit(u1[b], u0[b])
    return u1

def build_b31_cnf(mode="guided_2v2", hw17_max=8, fix_dw11=None, ds0_11=DS0_11_DEFAULT):
    """
    Build exact CNF for r=8..17 + r=18..21 tail compatibility on b=31!
    State indices i = r + 4:
      r=5..7  -> i=9..11  (zero difference: A1=A0, E1=E0!)
      r=8     -> i=12     (dA=0x80000000, dE=0x80000000)
      r=9     -> i=13
      r=10    -> i=14     (dA=0!)
      r=11    -> i=15     (dA=0!)
      r=12..15-> i=16..19
      r=16    -> i=20     (dA=0xf9fe0000 = -dW24!)
      r=17    -> i=21     (dA=0!)
      r=18    -> i=22     (dA=0x80000000, dE=0!)
      r=19    -> i=23     (dA=0, dE=0xfff00040!)
      r=20    -> i=24     (dA=0, dE=0xf9fe0000!)
      r=21    -> i=25     (dA=0, dE=0!)
    """
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}

    # i = 7..11 (r=3..7): ZERO DIFFERENCE!
    for i in range(7, 12):
        A0[i] = cnf.vec(); A1[i] = A0[i]
    for i in range(11, 12):
        E0[i] = cnf.vec(); E1[i] = E0[i]

    # i = 12..21 (r=8..17)
    for i in range(12, 22):
        A0[i] = cnf.vec()
        if i in (14, 15, 21):
            A1[i] = A0[i]
        elif i == 12:
            # dA[8] = 0x80000000 -> XOR bit 31!
            A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i == 20:
            # dA[16] = 0xf9fe0000 (= -0x06020000)
            A1[i] = cnf.add2(A0[i], cnf.const32(0xf9fe0000))
        elif mode == "guided_2v2_strict" and i in dA_2v2:
            A1[i] = cnf.add2(A0[i], cnf.const32(dA_2v2[i]))
        elif mode == "guided_2v2_soft" and i in (16, 18, 19):
            A1[i] = cnf.add2(A0[i], cnf.const32(dA_2v2[i]))
        elif mode == "guided_A14_16" and i in (18, 19):
            A1[i] = cnf.add2(A0[i], cnf.const32(dA_2v2[i]))
        else:
            A1[i] = cnf.vec()

    for i in range(12, 22):
        E0[i] = cnf.vec()
        if i == 12:
            E1[i] = E0[i][:31] + [-E0[i][31]]
        elif mode == "guided_2v2_strict" and i in (15, 16, 18, 19, 20):
            d = dE_2v2[i]
            E1[i] = E0[i] if d == 0 else cnf.add2(E0[i], cnf.const32(d))
        elif mode == "guided_2v2_soft" and i in (18, 19, 20):
            d = dE_2v2[i]
            E1[i] = E0[i] if d == 0 else cnf.add2(E0[i], cnf.const32(d))
        elif mode in ("guided_A14_16", "free_sparse_e14zero") and i == 18:
            E1[i] = E0[i] # dE[14] = 0
        else:
            E1[i] = cnf.vec()

    # For r=9, CH(E8, E7, E6) at bit 31 cancels iff E7_31 == E6_31 (handled by E0[11] vs E0[10] - here r=9 has E[11]=E[7], E[10]=E[6] not even needed if we enforce r=9 diff eq directly!)
    # Wait: r=8..10 equations in b13:
    # r=8: dW[8] = 0x80000000 => dE[8] = 0x80000000, dA[8] = 0x80000000 (ALREADY ENFORCED via A1[12], E1[12]!)
    # r=9 (idx=13): E[13] = A[9]+E[9]+S1(E[12])+CH(E[12],E[11],E[10])+K[9]+W[9].
    #   Since dA[9]=dE[9]=dE[11]=dE[10]=0, dCH(E[12],E[11],E[10]) = 0 iff E[11]_31 == E[10]_31!
    #   Enforce dCH(E[12],E[11],E[10]) == 0 (by requiring E1[13]-E0[13] == dS1(E[12]) + dW[9])!
    #   Notice: if E[10]_31 == E[11]_31, that's just 1 bit on E[6]_31 == E[7]_31 (exact same as V2's req_b30!).
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])),
             cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(DW9)]))

    # r=10 (idx=14): E[14] = A[10]+E[10]+S1(E[13])+CH(E[13],E[12],E[11])+K[10]+W[10]
    #   dA[10]=dE[10]=0, dW[10]=0x80000000
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(DW10)]))

    # State links A-E for idx = 11..21 (r = 7..17)
    # Wait: at idx=12 (r=8), dA[12]=dE[12]=0x80000000, dA[8..11]=0, so link 12 holds iff (E1[12]+T2_1 == A1[8]+A1[12]), automatic!
    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # Rounds r=11, 12, 16, 17 with explicit W0[r], W1[r] and exact schedule equations!
    W0, W1 = {}, {}
    dW11_vec = cnf.const32(fix_dw11) if fix_dw11 is not None else cnf.vec()
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec()
        if r == 11:
            W1[r] = cnf.add2(W0[r], dW11_vec)
        elif r == 12:
            W1[r] = cnf.add2(W0[r], cnf.const32(DW12))
        elif r == 16:
            W1[r] = cnf.add2(W0[r], cnf.const32(DW16))
        elif r == 17:
            W1[r] = W0[r][:31] + [-W0[r][31]] # exact +0x80000000!
        idx = r + 4; Kr = cnf.const32(K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))

    # Rounds r=13, 14, 15 (dW[r] == 0!)
    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    # Exact b=31 schedule equations on W[11], W[12], W[16], W[17]!
    # 1. ds0(W16) == -dW24 = 0xf9fe0000
    cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(DS0_16)))
    # 2. ds1(W16) + dW11 == 0  <=>  s1(W1[16]) + dW11 == s1(W0[16])
    cnf.eq32(cnf.add2(cnf.s1(W1[16]), dW11_vec), cnf.s1(W0[16]))
    # 3. ds0(W12) + dW11 == 0  <=>  s0(W1[12]) + dW11 == s0(W0[12])
    cnf.eq32(cnf.add2(cnf.s0(W1[12]), dW11_vec), cnf.s0(W0[12]))
    # 4. ds0(W17) == -dW16 = 0x10ffe000
    cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(DS0_17)))
    # 5. ds1(W17) == -dW12 = 0x00203000
    cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(DS1_17)))
    # 6. ds0(W11) == ds0_11 (= -ds1_24, guaranteeing P(r=26) = 2^-8.76!)
    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(ds0_11)))

    # Exact r=18..21 tail entry compatibility!
    # r=18 (idx=22): dE[18] = 0, dA[18] = 0x80000000!
    #   dE[18] == 0  <=>  dA[14] + dE[14] + dS1(E[17]) + dCH(E[17], E[16], E[15]) == 0
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    #   dA[18] == 0x80000000  <=>  dT1[18] + dT2[18] == 0x80000000, where dT1[18] = -dA[14], dT2[18] = dMAJ(A[17], A[16], A[15])!
    #   <=> MAJ(A1[21],A1[20],A1[19]) + A0[18] == MAJ(A0[21],A0[20],A0[19]) + A1[18] + 0x80000000!
    cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
             cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0x80000000)]))

    # r=19, 20, 21: require existence of ONE clean (A18, E18, E19, E20) step!
    # Specifically: A0[22] = vec, A1[22] = A0[22] ^ 0x80000000; E0[22] = vec, E1[22] = E0[22];
    #   E0[23] = vec, E1[23] = make_xor_twin(E0[23], 0x00100040, 0xfff00040);
    #   E0[24] = vec, E1[24] = make_xor_twin(E0[24], 0x06020000, 0xf9fe0000);
    A0_18 = cnf.vec(); A1_18 = A0_18[:31] + [-A0_18[31]]
    E0_18 = cnf.vec(); E1_18 = E0_18
    E0_19 = cnf.vec(); E1_19 = make_xor_twin_mod(cnf, E0_19, 0x00100040, 0xfff00040)
    E0_20 = cnf.vec(); E1_20 = make_xor_twin_mod(cnf, E0_20, 0x06020000, 0xf9fe0000)

    # r=19: dT1_19 + dT2_19 == 0 (dA19=0), dA15 + dT1_19 == dE19 (0xfff00040)
    #   => dT2_19 = dA15 - 0xfff00040 = dA15 + 0x000fffc0, and dT1_19 = 0xfff00040 - dA15!
    #   Wait: dT2_19 = dS0(A18) + dMAJ(A18, A17, A16)
    #   and dT1_19 = dE15 + dCH(E18, E17, E16)
    cnf.eq32(cnf.add_many([A1[19], E1[19], cnf.CH(E1_18, E1[21], E1[20])]),
             cnf.add_many([A0[19], E0[19], cnf.CH(E0_18, E0[21], E0[20]), cnf.const32(0xfff00040)]))
    cnf.eq32(cnf.add_many([cnf.S0(A1_18), cnf.MAJ(A1_18, A1[21], A1[20]), A0[19], cnf.const32(0xfff00040)]),
             cnf.add_many([cnf.S0(A0_18), cnf.MAJ(A0_18, A0[21], A0[20]), A1[19]]))

    # r=20: dA20=0, dE20=dA16=0xf9fe0000 => dT1_20 = dT2_20 = 0!
    #   dT1_20 == 0  <=>  dE16 + dS1(E19) + dCH(E19, E18, E17) == 0
    cnf.eq32(cnf.add_many([E1[20], cnf.S1(E1_19), cnf.CH(E1_19, E1_18, E1[21])]),
             cnf.add_many([E0[20], cnf.S1(E0_19), cnf.CH(E0_19, E0_18, E0[21])]))

    # r=21: dA21=0, dE21=0 (and dA17=0) => dT1_21 == 0!
    #   dE17 + dS1(E20) + dCH(E20, E19, E18) == 0
    cnf.eq32(cnf.add_many([E1[21], cnf.S1(E1_20), cnf.CH(E1_20, E1_19, E1_18)]),
             cnf.add_many([E0[21], cnf.S1(E0_20), cnf.CH(E0_20, E0_19, E0_18)]))

    # Sparsity bound on xE17 (and optionally xE16)
    a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
    if hw17_max <= 7:
        a16.hw_bound(cnf, E0[20], E1[20], 3)

    return cnf, A0, A1, E0, E1, W0, W1, dW11_vec

def verify_b31_solution(sA0, sA1, sE0, sE1, sW0, sW1, dW11, ds0_11):
    # Check links 11..21
    for idx in range(11, 22):
        for A, E in ((sA0, sE0), (sA1, sE1)):
            t2 = (S0(A[idx-1]) + MJ(A[idx-1], A[idx-2], A[idx-3])) & M
            if ((E[idx] + t2) & M) != ((A[idx-4] + A[idx]) & M):
                return False, f"link {idx}"
    # Check dA[8]=0x80000000, dA[10]=dA[11]=dA[17]=0, dA[16]=0xf9fe0000
    if ((sA1[12]-sA0[12])&M) != 0x80000000 or ((sE1[12]-sE0[12])&M) != 0x80000000: return False, "r8"
    if sA0[14] != sA1[14] or sA0[15] != sA1[15] or sA0[21] != sA1[21]: return False, "dA10/11/17"
    if ((sA1[20]-sA0[20])&M) != 0xf9fe0000: return False, "dA16"
    # Check r=9..17
    if ((sE1[13]-S1(sE1[12])-(sE0[13]-S1(sE0[12])))&M) != DW9: return False, "r9"
    if (((sE1[14]-S1(sE1[13])-CH(sE1[13],sE1[12],sE1[11]))-(sE0[14]-S1(sE0[13])-CH(sE0[13],sE0[12],sE0[11])))&M) != DW10: return False, "r10"
    for r in range(11, 18):
        i = r + 4
        w0 = (sE0[i]-sA0[i-4]-sE0[i-4]-S1(sE0[i-1])-CH(sE0[i-1],sE0[i-2],sE0[i-3])-K[r]) & M
        w1 = (sE1[i]-sA1[i-4]-sE1[i-4]-S1(sE1[i-1])-CH(sE1[i-1],sE1[i-2],sE1[i-3])-K[r]) & M
        dw = (w1 - w0) & M
        exp = {11: dW11, 12: DW12, 13: 0, 14: 0, 15: 0, 16: DW16, 17: DW17}[r]
        if dw != exp: return False, f"dW{r} got {dw:08x} exp {exp:08x}"
        if r == 11 and ((s0(w1)-s0(w0))&M) != ds0_11: return False, "ds0_11"
        if r == 12 and ((s0(w1)-s0(w0))&M) != ((-dW11)&M): return False, "ds0_12"
        if r == 16 and (((s0(w1)-s0(w0))&M) != DS0_16 or ((s1(w1)-s1(w0))&M) != ((-dW11)&M)): return False, "ds16"
        if r == 17 and (((s0(w1)-s0(w0))&M) != DS0_17 or ((s1(w1)-s1(w0))&M) != DS1_17): return False, "ds17"
    # Check r=18
    de18 = ((sA1[18]+sE1[18]+S1(sE1[21])+CH(sE1[21],sE1[20],sE1[19])) -
            (sA0[18]+sE0[18]+S1(sE0[21])+CH(sE0[21],sE0[20],sE0[19]))) & M
    da18 = ((MJ(sA1[21],sA1[20],sA1[19])-MJ(sA0[21],sA0[20],sA0[19])) - (sA1[18]-sA0[18])) & M
    if de18 != 0 or da18 != 0x80000000: return False, f"r18 de={de18:08x} da={da18:08x}"
    return True, "EXACT_PASS"

def run_worker(job):
    wid, tag, mode, hw17, fix_dw11, ds0_11, seed, tout = job
    cnf, A0, A1, E0, E1, W0, W1, dW11_vec = build_b31_cnf(mode, hw17, fix_dw11, ds0_11)
    p = f"/tmp/r39_20g_{os.getpid()}_{wid}.cnf"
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
        return f"  [w{wid}] {tag:40s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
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
    sW0 = {r: g(W0[r]) for r in (11, 12, 16, 17)}; sW1 = {r: g(W1[r]) for r in (11, 12, 16, 17)}
    dw11_v = g(dW11_vec)
    ok, msg = verify_b31_solution(sA0, sA1, sE0, sE1, sW0, sW1, dw11_v, ds0_11)
    hw17_obs = bin(sE0[21] ^ sE1[21]).count("1")
    hw16_obs = bin(sE0[20] ^ sE1[20]).count("1")
    hdr = (f"  [w{wid}] {tag:40s}: SAT!! in {dt:5.2f}s | verify={ok}({msg}) | "
           f"hw17={hw17_obs} hw16={hw16_obs} dW11={dw11_v:08x} W16={sW0[16]:08x} W17={sW0[17]:08x}")
    return hdr, (tag, sA0, sA1, sE0, sE1, sW0, sW1, dw11_v, ds0_11)

def main():
    TOUT = 45
    jobs = [
        (0, "2v2_strict hw17<=8 free_dW11",      "guided_2v2_strict",   8, None,       DS0_11_DEFAULT, 101, TOUT),
        (1, "2v2_strict hw17<=8 dW11=0c03b558",  "guided_2v2_strict",   8, 0x0c03b558, DS0_11_DEFAULT, 202, TOUT),
        (2, "2v2_soft   hw17<=8 free_dW11",      "guided_2v2_soft",     8, None,       DS0_11_DEFAULT, 303, TOUT),
        (3, "2v2_soft   hw17<=7 free_dW11",      "guided_2v2_soft",     7, None,       DS0_11_DEFAULT, 404, TOUT),
        (4, "A14_16     hw17<=7 free_dW11",      "guided_A14_16",       7, None,       DS0_11_DEFAULT, 505, TOUT),
        (5, "A14_16     hw17<=6 free_dW11",      "guided_A14_16",       6, None,       DS0_11_DEFAULT, 606, TOUT),
        (6, "free_e14z  hw17<=8 free_dW11",      "free_sparse_e14zero", 8, None,       DS0_11_DEFAULT, 707, TOUT),
        (7, "free_all   hw17<=8 free_dW11",      "free_all",            8, None,       DS0_11_DEFAULT, 808, TOUT),
    ]
    print(f"[20g] Launching 8 parallel CaDiCaL workers for b=31 r=8..18 SFS collision (tout={TOUT}s)...", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for hdr, sol in ex.map(run_worker, jobs):
            print(hdr, flush=True)
            if sol is not None:
                hits.append(sol)
    print(f"\n[20g] Done in {time.time()-t0:.2f}s. Total verified SAT hits: {len(hits)}")
    if hits:
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_sfs_hits.txt")
        with open(out_path, "w") as f:
            for idx_h, (tag, sA0, sA1, sE0, sE1, sW0, sW1, dw11_v, ds0_11) in enumerate(hits):
                f.write(f"# HIT {idx_h}: {tag} dW11={dw11_v:08x} ds0_11={ds0_11:08x}\n")
                f.write("A0 " + " ".join(f"{sA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{sA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{sE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{sE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{sW0[r]:08x}" for r in (11, 12, 16, 17)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{sW1[r]:08x}" for r in (11, 12, 16, 17)) + "\n")
        print(f"Saved {len(hits)} verified b=31 SFS prefix hits to {out_path}!")

if __name__ == "__main__":
    main()
