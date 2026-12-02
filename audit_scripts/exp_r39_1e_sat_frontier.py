#!/usr/bin/env python3
"""
exp_r39_1e_sat_frontier.py — Exact SAT Frontier Ladder on FreeE[18..21] + FreeDf vs V2diff!
Tests the exact boundary where SAT flips to UNSAT (d=7..8, hw=7..9) AND checks whether
FreeE18..21 + V2diff or FreeE18..21 + FreeDf yields |T| > 172,800 (2^{17.40})!
"""
import sys, time, subprocess, os, math, shutil, random
from concurrent.futures import ThreadPoolExecutor
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import r39tail as rt
from exp_r39_1d_freeE_breakthrough import run_job

t0 = time.time()
jobs = [
    # 1. Exact SAT/UNSAT boundary for FreeE18..21 + V2diff (H6 was UNSAT at 6,6 in 20.7s!)
    ("S1. FreeE18..21 V2diff d<=7 hw<=9",  21, False, 7, 9, 45),
    ("S2. FreeE18..21 V2diff d<=7 hw<=8",  21, False, 7, 8, 45),
    ("S3. FreeE18..21 V2diff d<=8 hw<=7",  21, False, 8, 7, 45),
    ("S4. FreeE18..21 V2diff d<=7 hw<=7",  21, False, 7, 7, 45),
    # 2. Warm ladder for FreeE18 + FreeDf and FreeE18..21 + FreeDf (checking SAT speed!)
    ("S5. FreeE18     FreeDf d<=8 hw<=9",  18, True,  8, 9, 45),
    ("S6. FreeE18     FreeDf d<=7 hw<=8",  18, True,  7, 8, 45),
    ("S7. FreeE18..21 FreeDf d<=8 hw<=8",  21, True,  8, 8, 45),
    ("S8. FreeE18..21 FreeDf d<=7 hw<=7",  21, True,  7, 7, 45),
]

print("=== EXPERIMENT R39-1e: EXACT SAT FRONTIER LADDER (FreeE18..21 & FreeDf) ===")
with ThreadPoolExecutor(max_workers=8) as ex:
    for r in ex.map(run_job, jobs):
        print(r)
        sys.stdout.flush()
print(f"\nCompleted in {time.time() - t0:.2f}s.")
