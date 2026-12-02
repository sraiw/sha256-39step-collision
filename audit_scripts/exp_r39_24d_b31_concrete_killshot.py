#!/usr/bin/env python3
"""exp_r39_24d_b31_concrete_killshot.py — Concrete Full-Forward SHA-39 Instantiation of 24c b=31 Matches!

Takes the 90 complete 14-round b=31 differential matches found by exp_r39_24c_mitm_bridge.c
(up to +3.51 bits better than V2 in r=18..23 SMC, with dE[18]==0 and hw(dE17) as low as 8!!):
  Stage A (4-P-Core fast screen, tout=6s):
    100% CONCRETE AE_14..21 + ALL r=9..18 diff_eq (W_diff_ONLY) with exact (L_front, R_tail, dA17, dE17)!
    Filters out any concrete AE contradictions in milliseconds; keeps ONLY 100% concrete-AE-SAT hits!
  Stage B (4-P-Core full schedule killshot, tout=45s):
    Enforces FULL concrete W12 (s0) + W16 (s0, s1) + W17 (s0, s1) + AE_14..21 + r=9..18!
    Runs 100% full-forward SHA-256 verification (r=8..21) and saves verified witnesses!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22
import exp_r39_22k_b31_EXACT_58K_BREAKTHROUGH as k22

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def load_fronts(path):
    res = []
    with open(path) as f:
        for line in f:
            p = line.split()
            if len(p) != 16: continue
            res.append(dict(
                par=int(p[0]), dw11=int(p[1],16), pm=int(p[2]), score=int(p[3]),
                dE={13:int(p[4],16), 14:int(p[6],16), 15:int(p[7],16), 16:int(p[8],16)},
                dA={13:int(p[5],16), 16:int(p[9],16)},
                xE={13:int(p[10],16), 14:int(p[12],16), 15:int(p[13],16), 16:int(p[14],16)},
                xA={13:int(p[11],16), 16:int(p[15],16)},
            ))
    return res

def load_tails(path):
    res = []
    with open(path) as f:
        lines = [l.strip() for l in f if l.strip()]
    i = 0
    while i < len(lines):
        if not lines[i].startswith("#"): i += 1; continue
        hdr = lines[i]
        a0 = [int(x,16) for x in lines[i+1].split()[1:]]
        a1 = [int(x,16) for x in lines[i+2].split()[1:]]
        e0 = [int(x,16) for x in lines[i+3].split()[1:]]
        e1 = [int(x,16) for x in lines[i+4].split()[1:]]
        i += 5
        smc = float(hdr.split("smc=")[1].split()[0])
        if smc < -100.0: continue
        dE19t = int(hdr.split("dE19=")[1].split()[0], 16) if "dE19=" in hdr else 0xfff00040
        res.append(dict(
            hdr=hdr, smc=smc, dE19_tail=dE19t,
            dA={18:(a1[0]-a0[0])&M, 19:(a1[1]-a0[1])&M, 20:(a1[2]-a0[2])&M},
            xA={18:a0[0]^a1[0], 19:a0[1]^a1[1], 20:a0[2]^a1[2]},
            dE={19:(e1[1]-e0[1])&M, 20:(e1[2]-e0[2])&M, 21:(e1[3]-e0[3])&M},
            xE={19:e0[1]^e1[1], 20:e0[2]^e1[2], 21:e0[3]^e1[3]},
        ))
    # Append [w0] as last entry (matches 24c!)
    res.append(dict(
        hdr="[w0] smc=-60.62 gain=+0.91", smc=-60.62, dE19_tail=0xfff00040,
        dA={18:0x7ff80040, 19:0x1ff3fe40, 20:0xf9fe0000},
        xA={18:0x80080040, 19:0x200c0240, 20:0x0a020000},
        dE={19:0xe0000000, 20:0x00000200, 21:0x00fac803},
        xE={19:0x20000000, 20:0x00000200, 21:0x01053803},
    ))
    return res

def pin_signed_word(cnf, xmask, dmod):
    """Pin exact signed bits (0/1 on active bits) when carry-free, else exact (x, d) pair!"""
    w0 = cnf.vec()
    rhs = (xmask - dmod) & M
    if (rhs & 1) == 0:
        wm = xmask & 0x7fffffff
        wv = (rhs >> 1) & 0x7fffffff
        if (wv & ~wm) == 0:
            w1 = []
            for b in range(32):
                if (xmask >> b) & 1:
                    if b < 31:
                        b0 = (wv >> b) & 1
                        cnf.eq_bit(w0[b], cnf.ONE if b0 else cnf.ZERO)
                        w1.append(cnf.ZERO if b0 else cnf.ONE)
                    else:
                        w1.append(-w0[31])
                else:
                    w1.append(w0[b])
            return w0, w1
    w1 = [cnf.var() if ((xmask >> b) & 1) else w0[b] for b in range(32)]
    c22.diff_eq(cnf, [(w0, w1)], [], dmod)
    return w0, w1

def build_b31_from_hit(lf, rt, dA17, xA17, dE17, xE17, pin_17_mode="d_only", include_W=()):
    """
    pin_17_mode: 'xd' (pin x & d of A17,E17), 'd_only' (pin dA17,dE17; free x), 'free' (both free!)
    include_W: tuple of message rounds with full linear constraints, e.g. (), (12,17), (12,16,17)
    """
    dw11 = lf["dw11"]
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(10, 22):
        if i in (10, 11, 14, 15, 21):
            A0[i] = cnf.vec(); A1[i] = A0[i]
        elif i == 12:
            A0[i] = cnf.vec(); A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i in (13, 16):
            A0[i], A1[i] = pin_signed_word(cnf, lf["xA"][i], lf["dA"][i])
        elif i in (18, 19, 20):
            A0[i], A1[i] = pin_signed_word(cnf, rt["xA"][i], rt["dA"][i])
        elif i == 17:
            if pin_17_mode == "xd":
                A0[i], A1[i] = pin_signed_word(cnf, xA17, dA17)
            elif pin_17_mode == "d_only":
                A0[i] = cnf.vec(); A1[i] = cnf.add2(A0[i], cnf.const32(dA17))
            else:
                A0[i] = cnf.vec(); A1[i] = cnf.vec()

    for i in range(11, 22):
        if i in (11, 18):
            E0[i] = cnf.vec(); E1[i] = E0[i]
        elif i == 12:
            E0[i] = cnf.vec(); E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i in (13, 14, 15, 16):
            E0[i], E1[i] = pin_signed_word(cnf, lf["xE"][i], lf["dE"][i])
        elif i in (19, 20, 21):
            E0[i], E1[i] = pin_signed_word(cnf, rt["xE"][i], rt["dE"][i])
        elif i == 17:
            if pin_17_mode == "xd":
                E0[i], E1[i] = pin_signed_word(cnf, xE17, dE17)
            elif pin_17_mode == "d_only":
                E0[i] = cnf.vec(); E1[i] = cnf.add2(E0[i], cnf.const32(dE17))
            else:
                E0[i] = cnf.vec(); E1[i] = cnf.vec()

    # 100% CONCRETE AE_14..21!
    for idx in range(14, 22):
        s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
        mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
        t2_0 = cnf.add2(s0_0, mj_0)
        cnf.eq32(cnf.add2(E0[idx], t2_0), cnf.add2(A0[idx-4], A0[idx]))
        t2_1 = t2_0 if (s0_0 == s0_1 and mj_0 == mj_1) else cnf.add2(s0_1, mj_1)
        cnf.eq32(cnf.add2(E1[idx], t2_1), cnf.add2(A1[idx-4], A1[idx]))

    c22.diff_eq(cnf, [(E0[13], E1[13]), e22.fold_S0_pair(cnf, A0[12], A1[12], True),
                      e22.fold_MAJ_pair(cnf, A0[12], A0[11], A0[10], A1[12], A1[11], A1[10], True)], [(A0[13], A1[13])], 0)
    c22.diff_eq(cnf, [(E0[13], E1[13])], [e22.fold_S1_pair(cnf, E0[12], E1[12], True)], h20.DW9)
    c22.diff_eq(cnf, [(E0[14], E1[14])],
                [e22.fold_S1_pair(cnf, E0[13], E1[13], True),
                 e22.fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], h20.DW10)
    c22.diff_eq(cnf, [(E0[15], E1[15])],
                [e22.fold_S1_pair(cnf, E0[14], E1[14], True),
                 e22.fold_CH_pair(cnf, E0[14], E0[13], E0[12], E1[14], E1[13], E1[12], True)], dw11)

    W0, W1 = {}, {}
    dW_map = {12: h20.DW12, 13: 0, 14: 0, 15: 0, 16: h20.DW16, 17: h20.DW17}
    sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11) & M)
    sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11) & M)
    for r in range(12, 18):
        i = r + 4
        if r in include_W:
            W0[r] = cnf.vec()
            if r == 12: W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12); h20.apply_lin_w(cnf, W0[r], sp12, "s0")
            elif r == 16: W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16); h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0"); h20.apply_lin_w(cnf, W0[r], sp16, "s1")
            elif r == 17: W1[r] = W0[r][:31] + [-W0[r][31]]; h20.apply_lin_w(cnf, W0[r], h20.W17_s0, "s0"); h20.apply_lin_w(cnf, W0[r], h20.W17_s1, "s1")
            Kr = cnf.const32(K[r])
            s1_0, s1_1 = e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], False)
            ch_0, ch_1 = e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], False)
            cnf.eq32(E0[i], cnf.add_many([A0[i-4], E0[i-4], s1_0, ch_0, Kr, W0[r]]))
            cnf.eq32(E1[i], cnf.add_many([A1[i-4], E1[i-4], s1_1, ch_1, Kr, W1[r]]))
        else:
            c22.diff_eq(cnf, [(E0[i], E1[i])],
                        [(A0[i-4], A1[i-4]), (E0[i-4], E1[i-4]),
                         e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                         e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)], dW_map[r])

    c22.diff_eq(cnf, [(A0[18], A1[18]), e22.fold_S1_pair(cnf, E0[21], E1[21], True),
                      e22.fold_CH_pair(cnf, E0[21], E0[20], E0[19], E1[21], E1[20], E1[19], True)], [], 0)
    c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0x80000000)
    return cnf, A0, A1, E0, E1, W0, W1

def verify_and_extract(cnf, A0, A1, E0, E1, vals, dw11):
    cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(10, 22)}
    cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(10, 22)}
    cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
    cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
    for idx in (13, 12, 11):
        cA0[idx-4] = (cE0[idx] - cA0[idx] + S0(cA0[idx-1]) + MJ(cA0[idx-1], cA0[idx-2], cA0[idx-3])) & M
        cA1[idx-4] = cA0[idx-4]
    cW0, cW1 = {}, {}
    for r in range(11, 18):
        i = r + 4
        cW0[r] = (cE0[i] - cA0[i-4] - cE0[i-4] - S1(cE0[i-1]) - CH(cE0[i-1], cE0[i-2], cE0[i-3]) - K[r]) & M
        cW1[r] = (cE1[i] - cA1[i-4] - cE1[i-4] - S1(cE1[i-1]) - CH(cE1[i-1], cE1[i-2], cE1[i-3]) - K[r]) & M
    obs_ds0_11 = (s0(cW1[11]) - s0(cW0[11])) & M
    ok, msg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, obs_ds0_11)
    return ok, msg, obs_ds0_11, cA0, cA1, cE0, cE1, cW0, cW1

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    fpath = sys.argv[1] if len(sys.argv) > 1 else os.path.join(dirp, "b31_24e_frontiers.txt")
    tpath = sys.argv[2] if len(sys.argv) > 2 else os.path.join(dirp, "b31_24e_tails.txt")
    hpath = sys.argv[3] if len(sys.argv) > 3 else os.path.join(dirp, "b31_24f_hits.txt")
    fronts = load_fronts(fpath)
    tails  = load_tails(tpath)
    raw_hits = []
    with open(hpath) as f:
        for line in f:
            p = line.split()
            if len(p) != 8: continue
            li, ri = int(p[0]), int(p[1])
            dw11, dA17, xA17, dE17, xE17 = int(p[2],16), int(p[3],16), int(p[4],16), int(p[5],16), int(p[6],16)
            smc = float(p[7])
            hw_mid = bin(xA17).count("1") + bin(xE17).count("1")
            raw_hits.append((smc, hw_mid, li, ri, dw11, dA17, xA17, dE17, xE17))
    print(f"[24d] Loaded {len(fronts)} fronts, {len(tails)} tails, {len(raw_hits)} 100%-exact 14R b=31 hits!", flush=True)
    # Sort by best SMC (highest = least negative!) then sparsest middle!
    raw_hits.sort(key=lambda x: (-x[0], x[1]))
    # Deduplicate by (li, ri, dA17, dE17) and pick top 48 diverse hits (at most 2 per (li, ri))!
    seen = set(); pair_cnt = {}; top_hits = []
    for h in raw_hits:
        k = (h[2], h[3], h[5], h[7]); pk = (h[2], h[3])
        if k in seen or pair_cnt.get(pk, 0) >= 2: continue
        seen.add(k); pair_cnt[pk] = pair_cnt.get(pk, 0) + 1; top_hits.append(h)
        if len(top_hits) >= 48: break

    print(f"=== [24d STAGE A] SCREENING TOP {len(top_hits)} b=31 14-ROUND MATCHES (100% CONCRETE AE_14..21 + W_diff_ONLY, tout=10s) ===", flush=True)
    t0 = time.time()
    def run_a(idx_h):
        idx, h = idx_h
        smc, hw_mid, li, ri, dw11, dA17, xA17, dE17, xE17 = h
        cnf, A0, A1, E0, E1, W0, W1 = build_b31_from_hit(fronts[li], tails[ri], dA17, xA17, dE17, xE17, "d_only", ())
        rc, dt, vals = k22.run_cadical_opts(cnf, [], 101 + idx, 10, f"24da_{idx}")
        st = {10: "CONCRETE_AE_SAT!!", 20: "UNSAT"}.get(rc, "TO")
        return idx, h, rc, dt, len(cnf.cl), st, vals

    sat_a = []; to_a = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for idx, h, rc, dt, ncl, st, vals in ex.map(run_a, enumerate(top_hits)):
            smc, hw_mid, li, ri, dw11, dA17, xA17, dE17, xE17 = h
            if rc != 20 or idx < 8:
                print(f"  [#{idx:2d}] L#{li:4d}(dw11={dw11:08x})<->R#{ri:2d} smc={smc:6.2f}({smc+61.53:+.2f}b) hwmid={hw_mid:2d} | {st:17s} in {dt:5.2f}s (cl={ncl})", flush=True)
            if rc == 10: sat_a.append(h)
            elif rc != 20: to_a.append(h)
    print(f"[24d STAGE A] Done in {time.time()-t0:.2f}s | CONCRETE_AE_SAT={len(sat_a)} | TO={len(to_a)} | UNSAT={len(top_hits)-len(sat_a)-len(to_a)}\n", flush=True)

    # STAGE B: Escalate top 8 SAT (or TO if SAT empty) to FULL CONCRETE W12+W16+W17 (60s)!
    cand_b = (sat_a + to_a)[:8]
    if not cand_b:
        print("[24d] All top hits were concrete-AE UNSAT -> trying FREE dA17/dE17 on top 4 (L, R) pairs!", flush=True)
        pairs = []
        for h in raw_hits:
            if (h[2], h[3]) not in [(x[2], x[3]) for x in pairs]:
                pairs.append(h)
            if len(pairs) >= 4: break
        cand_b = pairs
        mode_b = "free"
    else:
        mode_b = "d_only"

    print(f"=== [24d STAGE B] FULL CONCRETE SHA-39 KILLSHOT (W12+W16+W17 + AE_14..21, mode={mode_b}, tout=60s) ===", flush=True)
    def run_b(idx_h):
        idx, h = idx_h
        smc, hw_mid, li, ri, dw11, dA17, xA17, dE17, xE17 = h
        cnf, A0, A1, E0, E1, W0, W1 = build_b31_from_hit(fronts[li], tails[ri], dA17, xA17, dE17, xE17, mode_b, (12, 16, 17))
        rc, dt, vals = k22.run_cadical_opts(cnf, [], 501 + idx, 60, f"24db_{idx}")
        st = {10: "*** FULL_CONCRETE_SAT!! ***", 20: "UNSAT"}.get(rc, "TO")
        if rc != 10:
            return f"  [B#{idx}] L#{li}<->R#{ri} smc={smc:.2f}({smc+61.53:+.2f}b) : {st:26s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
        ok, msg, ds0_11, cA0, cA1, cE0, cE1, cW0, cW1 = verify_and_extract(cnf, A0, A1, E0, E1, vals, dw11)
        return (f"  [B#{idx}] L#{li}<->R#{ri} smc={smc:.2f}({smc+61.53:+.2f}b) : {st} in {dt:5.2f}s | verify={ok}({msg}) | ds0_11={ds0_11:08x} W16={cW0[16]:08x} W17={cW0[17]:08x}",
                (li, ri, smc, dw11, ds0_11, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)

    verified = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg, sol in ex.map(run_b, enumerate(cand_b)):
            print(msg, flush=True)
            if sol is not None: verified.append(sol)

    print(f"\n[24d] TOTAL 100% FULL-FORWARD VERIFIED CONCRETE b=31 BREAKTHROUGH HITS = {len(verified)}!!")
    if verified:
        outp = os.path.join(dirp, "b31_24d_CONCRETE_VERIFIED.txt")
        with open(outp, "w") as f:
            for k, (li, ri, smc, dw11, ds0_11, cA0, cA1, cE0, cE1, cW0, cW1) in enumerate(verified):
                f.write(f"# CONCRETE VERIFIED b=31 HIT {k}: L#{li}<->R#{ri} smc={smc:.2f} dW11={dw11:08x} ds0_11={ds0_11:08x}\n")
                f.write("A0 " + " ".join(f"{i}:{cA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{cA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{cE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{cE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{cW0[r]:08x}" for r in sorted(cW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{cW1[r]:08x}" for r in sorted(cW1)) + "\n")
        print(f"SAVED {len(verified)} CONCRETE VERIFIED b=31 BREAKTHROUGH WITNESSES to {outp}!")

if __name__ == "__main__":
    main()
