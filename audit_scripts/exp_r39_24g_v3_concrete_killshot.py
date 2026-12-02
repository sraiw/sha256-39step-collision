#!/usr/bin/env python3
"""exp_r39_24g_v3_concrete_killshot.py — Concrete Full-Forward SHA-39 Instantiation of 24f V3 Matches!

Takes the 100%-exact 14-round V3 (b=30) matches found by exp_r39_24f_fast_universal_bridge.c
(including L#0=V2 <-> 19l#13 (+4.71b), L#9 <-> 19l#03 (+5.02b), L#45 <-> V3#1 (+5.16b!!)):
  Step 0: Self-test builder on concrete V2 (MUST solve SAT in < 3s!).
  Step 1 (4-P-Core fast screen, tout=6s): 100% CONCRETE AE_14..21 + ALL r=9..18 diff_eq (W_diff_ONLY).
  Step 2 (4-P-Core FULL concrete killshot, tout=60s): Full W_LIN[11,12,16,17] + AE_11..21 + r=8..18
          + 100% full-forward verification via b13.verify_spine!
"""
import sys, os, time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22
import exp_r39_22k_b31_EXACT_58K_BREAKTHROUGH as k22

M = b13.M
K = b13.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def load_v3_fronts(path):
    # L#0 = exact V2 frontier (identical to 24f!)
    v2 = dict(
        dE={13:0xf8780fe0, 14:0xa0dfb11a, 15:0xb8080100, 16:0x3c3e0000},
        dA={13:0x087a0ee0, 16:0x04c00000},
        xE={13:0x08b81020, 14:0xa1204eea, 15:0x48080100, 16:0x44c20000},
        xA={13:0x088a1120, 16:0x04c00000},
    )
    res = [v2]
    with open(path) as f:
        for line in f:
            toks = [int(x, 16) for x in line.split()]
            if len(toks) != 12: continue
            res.append(dict(
                dE={13:toks[0], 14:toks[2], 15:toks[3], 16:toks[4]},
                dA={13:toks[1], 16:toks[5]},
                xE={13:toks[6], 14:toks[8], 15:toks[9], 16:toks[10]},
                xA={13:toks[7], 16:toks[11]},
            ))
    return res

def load_v3_tails(path):
    recs = c13.load_v3_top(path)
    res = []
    for hdr, a0, a1, e0, e1 in recs:
        smc = float(hdr.split("smc=")[1].split()[0])
        res.append(dict(
            hdr=hdr, smc=smc,
            dA={18:(a1[0]-a0[0])&M, 19:(a1[1]-a0[1])&M, 20:(a1[2]-a0[2])&M},
            xA={18:a0[0]^a1[0], 19:a0[1]^a1[1], 20:a0[2]^a1[2]},
            dE={18:(e1[0]-e0[0])&M, 19:(e1[1]-e0[1])&M, 20:(e1[2]-e0[2])&M, 21:(e1[3]-e0[3])&M},
            xE={18:e0[0]^e1[0], 19:e0[1]^e1[1], 20:e0[2]^e1[2], 21:e0[3]^e1[3]},
        ))
    return res

def pin_signed_word(cnf, xmask, dmod):
    if xmask == 0 and dmod == 0:
        w0 = cnf.vec(); return w0, w0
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

def build_v3_from_hit(lf, rt, dA17, xA17, dE17, xE17, pin_17_mode="d_only", include_W=()):
    """
    b=30 (V3) 10-round r=8..18 concrete CNF (100% concrete AE_14..21 + r=9..18).
    """
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(10, 22):
        if i in (10, 11, 14, 15, 21):
            A0[i] = cnf.vec(); A1[i] = A0[i]
        elif i == 12:
            A0[i] = cnf.vec(); cnf.eq_bit(A0[i][30], cnf.ZERO)
            A1[i] = A0[i][:30] + [cnf.ONE, A0[i][31]]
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
        if i == 11:
            E0[i] = cnf.vec(); E1[i] = E0[i]
        elif i == 12:
            E0[i] = cnf.vec(); cnf.eq_bit(E0[i][30], cnf.ZERO)
            E1[i] = E0[i][:30] + [cnf.ONE, E0[i][31]]
        elif i in (13, 14, 15, 16):
            E0[i], E1[i] = pin_signed_word(cnf, lf["xE"][i], lf["dE"][i])
        elif i in (18, 19, 20, 21):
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
    c22.diff_eq(cnf, [(E0[13], E1[13])], [e22.fold_S1_pair(cnf, E0[12], E1[12], True)], b13.dW_mod[9])
    c22.diff_eq(cnf, [(E0[14], E1[14])],
                [e22.fold_S1_pair(cnf, E0[13], E1[13], True),
                 e22.fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], b13.dW_mod[10])

    W0, W1 = {}, {}
    for r in range(11, 18):
        i = r + 4
        if r in include_W:
            xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
            W0[r] = cnf.vec()
            W1[r] = e13.make_xor_twin(cnf, W0[r], xw, b13.dW_mod[r])
            for b in range(32):
                if (s0m >> b) & 1: e13.add_lin_s0_bit(cnf, W0[r], b, (s0v >> b) & 1)
                if (s1m >> b) & 1: e13.add_lin_s1_bit(cnf, W0[r], b, (s1v >> b) & 1)
            Kr = cnf.const32(K[r])
            s1_0, s1_1 = e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], False)
            ch_0, ch_1 = e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], False)
            cnf.eq32(E0[i], cnf.add_many([A0[i-4], E0[i-4], s1_0, ch_0, Kr, W0[r]]))
            cnf.eq32(E1[i], cnf.add_many([A1[i-4], E1[i-4], s1_1, ch_1, Kr, W1[r]]))
        else:
            if r == 11:
                c22.diff_eq(cnf, [(E0[i], E1[i])],
                            [e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                             e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)], b13.dW_mod[11])
            else:
                c22.diff_eq(cnf, [(E0[i], E1[i])],
                            [(A0[i-4], A1[i-4]), (E0[i-4], E1[i-4]),
                             e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                             e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)], b13.dW_mod[r])

    # r=18 exact eqs
    c22.diff_eq(cnf, [(A0[18], A1[18]), (E0[18], E1[18]),
                      e22.fold_S1_pair(cnf, E0[21], E1[21], True),
                      e22.fold_CH_pair(cnf, E0[21], E0[20], E0[19], E1[21], E1[20], E1[19], True)], [], 0)
    c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0xc0000000)
    return cnf, A0, A1, E0, E1

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    fronts = load_v3_fronts(os.path.join(dirp, "v3_19g_frontiers.txt"))

    # STEP 0: SELF-TEST ON V2!
    v2_rt = dict(
        hdr="V2", smc=-61.53,
        dA={i:(b13.Av1[i]-b13.Av0[i])&M for i in (18,19,20)},
        xA={i:b13.Av0[i]^b13.Av1[i] for i in (18,19,20)},
        dE={i:(b13.Ev1[i]-b13.Ev0[i])&M for i in (18,19,20,21)},
        xE={i:b13.Ev0[i]^b13.Ev1[i] for i in (18,19,20,21)},
    )
    cnf0, *_ = build_v3_from_hit(fronts[0], v2_rt, (b13.Av1[17]-b13.Av0[17])&M, b13.Av0[17]^b13.Av1[17],
                                 (b13.Ev1[17]-b13.Ev0[17])&M, b13.Ev0[17]^b13.Ev1[17], "xd", ())
    rc0, dt0, _ = k22.run_cadical_opts(cnf0, [], 101, 10, "v2st")
    print(f"[SELF-TEST V2 W_diff_ONLY xd]: { {10:'SAT!!', 20:'UNSAT'}.get(rc0,'TO')} in {dt0:.3f}s (cl={len(cnf0.cl)})", flush=True)
    if rc0 != 10:
        print("SELF-TEST FAILED — aborting!"); return

    # Load ALL 24f hits from BOTH v3_19l and v3_top!
    tails_19l = load_v3_tails(os.path.join(dirp, "v3_19l_de14zero.txt"))
    tails_top = load_v3_tails(os.path.join(dirp, "v3_top_tails.txt"))
    all_hits = []
    for tag_src, hpath, tlist in [("19l", os.path.join(dirp, "v3_24f_19l_hits.txt"), tails_19l),
                                  ("top", os.path.join(dirp, "v3_24f_top_hits.txt"), tails_top)]:
        if not os.path.exists(hpath): continue
        for line in open(hpath):
            p = line.split()
            if len(p) != 8: continue
            li, ri = int(p[0]), int(p[1])
            dA17, xA17, dE17, xE17 = int(p[3],16), int(p[4],16), int(p[5],16), int(p[6],16)
            smc = float(p[7])
            hw_mid = bin(xA17).count("1") + bin(xE17).count("1")
            all_hits.append((smc, hw_mid, tag_src, li, ri, tlist[ri], dA17, xA17, dE17, xE17))
    print(f"Loaded {len(all_hits)} total 100%-exact 14-round V3 matches across 19l + top!", flush=True)

    # Sort by best SMC (highest = least negative) & prioritize diverse (li, ri) including L#0!
    all_hits.sort(key=lambda x: (-x[0], x[1]))
    seen = set(); top_hits = []
    # First add any L#0 (V2 left frontier!) hits, then top by SMC!
    for h in [x for x in all_hits if x[3] == 0] + all_hits:
        k = (h[2], h[3], h[4], h[6], h[8])
        if k in seen: continue
        seen.add(k); top_hits.append(h)
        if len(top_hits) >= 40: break

    print(f"\n=== [24g STAGE A] SCREENING TOP {len(top_hits)} V3 14-ROUND MATCHES (CONCRETE AE_14..21 + W_diff_ONLY, tout=10s) ===", flush=True)
    def run_a(idx_h):
        idx, h = idx_h
        smc, hw_mid, src, li, ri, rt, dA17, xA17, dE17, xE17 = h
        cnf, A0, A1, E0, E1 = build_v3_from_hit(fronts[li], rt, dA17, xA17, dE17, xE17, "d_only", ())
        rc, dt, vals = k22.run_cadical_opts(cnf, [], 201 + idx, 10, f"24ga_{idx}")
        st = {10: "CONCRETE_AE_SAT!!", 20: "UNSAT"}.get(rc, "TO")
        return idx, h, rc, dt, len(cnf.cl), st

    sat_a = []; to_a = []
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for idx, h, rc, dt, ncl, st in ex.map(run_a, enumerate(top_hits)):
            smc, hw_mid, src, li, ri, rt, dA17, xA17, dE17, xE17 = h
            if rc != 20 or idx < 8:
                print(f"  [#{idx:2d}] {src} L#{li:2d}<->R#{ri:2d} smc={smc:6.2f}({smc+61.53:+.2f}b) hwmid={hw_mid:2d} | {st:17s} in {dt:5.2f}s (cl={ncl})", flush=True)
            if rc == 10: sat_a.append(h)
            elif rc != 20: to_a.append(h)
    print(f"[24g STAGE A] Done in {time.time()-t0:.2f}s | CONCRETE_AE_SAT={len(sat_a)} | TO={len(to_a)} | UNSAT={len(top_hits)-len(sat_a)-len(to_a)}\n", flush=True)

    # STAGE B: Escalate top 8 SAT/TO hits to FULL CONCRETE W11+W12+W16+W17 (45s)!
    cand_b = (sat_a + to_a)[:8]
    if not cand_b:
        print("[24g] No Stage-A survivors yet!")
        return

    print(f"=== [24g STAGE B] FULL CONCRETE V3 SHA-39 KILLSHOT (W11+W12+W16+W17 + AE_14..21, tout=45s) ===", flush=True)
    def run_b(idx_h):
        idx, h = idx_h
        smc, hw_mid, src, li, ri, rt, dA17, xA17, dE17, xE17 = h
        cnf, A0, A1, E0, E1 = build_v3_from_hit(fronts[li], rt, dA17, xA17, dE17, xE17, "d_only", (11, 12, 16, 17))
        rc, dt, vals = k22.run_cadical_opts(cnf, [], 701 + idx, 45, f"24gb_{idx}")
        st = {10: "*** FULL_CONCRETE_V3_SAT!! ***", 20: "UNSAT"}.get(rc, "TO")
        if rc != 10:
            return f"  [B#{idx}] {src} L#{li:2d}<->R#{ri:2d} smc={smc:.2f}({smc+61.53:+.2f}b) : {st:30s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
        cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(10, 22)}
        cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(10, 22)}
        cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
        cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
        for i in (13, 12, 11):
            cA0[i-4] = (cE0[i] - cA0[i] + S0(cA0[i-1]) + MJ(cA0[i-1], cA0[i-2], cA0[i-3])) & M
            cA1[i-4] = cA0[i-4]
        ok, why = b13.verify_spine(cA0, cA1, cE0, cE1)
        return (f"  [B#{idx}] {src} L#{li:2d}<->R#{ri:2d} smc={smc:.2f}({smc+61.53:+.2f}b) : {st} in {dt:5.2f}s | verify={ok}({why})!!",
                (src, li, ri, smc, cA0, cA1, cE0, cE1) if ok else None)

    verified = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg, sol in ex.map(run_b, enumerate(cand_b)):
            print(msg, flush=True)
            if sol is not None: verified.append(sol)

    print(f"\n[24g] TOTAL 100% FULL-FORWARD VERIFIED CONCRETE V3 BREAKTHROUGH HITS = {len(verified)}!!")
    if verified:
        outp = os.path.join(dirp, "v3_24g_CONCRETE_VERIFIED.txt")
        with open(outp, "w") as f:
            for k, (src, li, ri, smc, cA0, cA1, cE0, cE1) in enumerate(verified):
                f.write(f"# CONCRETE VERIFIED V3 HIT {k}: {src} L#{li}<->R#{ri} smc={smc:.2f}\n")
                f.write("A0 " + " ".join(f"{i}:{cA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{cA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{cE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{cE1[i]:08x}" for i in range(11, 22)) + "\n")
        print(f"SAVED {len(verified)} CONCRETE VERIFIED V3 WITNESSES to {outp}!")

if __name__ == "__main__":
    main()
