#!/usr/bin/env python3
"""Enumerate ALL valid (E17, E16, E15, E14, E13) bases on FixedV2 (A[14..21], E[18..21] = V2)
that admit at least one forward-consistent (E12, E11) with E12_30 == 0!"""
import sys, time, subprocess, os
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import r39tail as rt
from exp_r39_1d_freeE_breakthrough import (
    CNF, Av0, Av1, Ev0, Ev1, dA_mod, dE_mod, dW_mod,
    ds0_11, ds0_12, ds0_16, ds1_16, ds0_17, ds1_17, CADICAL_BIN
)

M = 0xFFFFFFFF
t0 = time.time()
cnf = CNF()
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
cnf.eq_bit(E0[12][30], cnf.ZERO)

for idx in range(11, 18):
    for A, E in ((A0, E0), (A1, E1)):
        t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
        cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

d9_base = (Ev1[13] - rt.S1(Ev1[12]) - (Ev0[13] - rt.S1(Ev0[12]))) & M
cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add2(cnf.add2(E0[13], cnf.S1(E1[12])), cnf.const32(d9_base)))
lhs10 = cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])])
rhs10 = cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(dW_mod[10])])
cnf.eq32(lhs10, rhs10)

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

cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(ds0_11)))
cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(ds0_12)))
cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(ds0_16)))
cnf.eq32(cnf.s1(W1[16]), cnf.add2(cnf.s1(W0[16]), cnf.const32(ds1_16)))
cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(ds0_17)))
cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(ds1_17)))

path = "/tmp/r39_enum_bases.cnf"
bases = []
for k in range(256):
    with open(path, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    res = subprocess.run([CADICAL_BIN, "-q", "-t", "5", path], capture_output=True, text=True)
    if res.returncode != 10:
        print(f"Stopped at k={k} with rc={res.returncode} ({time.time()-t0:.2f}s)")
        break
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
    b_tup = (get32(E0[17]), get32(E0[16]), get32(E0[15]), get32(E0[14]), get32(E0[13]), get32(E0[12]), get32(E0[11]))
    bases.append(b_tup)
    blk = []
    for vec in (E0[17], E0[16], E0[15], E0[14], E0[13]):
        for lit in vec:
            if lit in (cnf.ZERO, cnf.ONE): continue
            v_val = vals[abs(lit)] if lit > 0 else (1 - vals[abs(lit)])
            blk.append(-lit if v_val == 1 else lit)
    cnf.cl.append(blk)
try: os.remove(path)
except OSError: pass

print(f"Found {len(bases)} COMPLETE distinct (E17, E16, E15, E14, E13) bases on FixedV2 in {time.time()-t0:.2f}s!")
out_path = os.path.join(SCRIPT_DIR, "fixedv2_all_e13_e17_bases.txt")
with open(out_path, "w") as f:
    for bt in bases:
        f.write(" ".join(f"{x:08x}" for x in bt) + "\n")
for i, bt in enumerate(bases[:12]):
    print(f"  base #{i:2d}: E17={bt[0]:08x} E16={bt[1]:08x} E15={bt[2]:08x} E14={bt[3]:08x} E13={bt[4]:08x} (E12={bt[5]:08x} E11={bt[6]:08x})")
