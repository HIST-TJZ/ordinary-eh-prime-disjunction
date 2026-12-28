"""Replay the finite rational ledger only; not the analytical proof or Lean."""
import sys
import json
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
root = Path(__file__).resolve().parent
def load(name):
    return json.loads((root/name).read_text(encoding="utf-8"))
j=load("K32_final_exact.json")
c=load("K32_combined_coarse_exact.json")
d=load("K32_full_anchor_cheb_96_12_8.json")
t=load("all_order_cheb_tail_cut96_cert.json")
assert j["K"]==c["K"]==32
assert d["cut"]==t["cut"]==96 and d["W"]==t["W"]==12 and d["k"]==8
assert t["guard_failures"]==0 and c["guard_failures"]==0
assert all(sha256((root/Path(name).name).read_bytes()).hexdigest()==digest for name,digest in c["sources"].items())
assert sum(F(d[k]) for k in ("low","high","exit","rawtail"))==F(d["total_excl_initial"])
assert F(t["upper"])<=F(t["coarse_upper"])<=F(371,10**6)
assert F(d["total_excl_initial"])+F(t["upper"])==F(c["total_upper"])<F(1311,500)
assert F(c["total_upper"])<=F(j["hi0"])
assert sum(F(j[k]) for k in ("near","high","far"))==F(j["tot"])<1
assert F(j["margin"])==1-F(j["tot"])>0 and F(j["localMargin"])>0
assert F(j["odd"])<F(1,256)
assert len(j["guards"])==64 and all(g is True for g in j["guards"])
print("Finite ledger PASS:", float(F(j["tot"])), "margin",float(F(j["margin"])))
print("Recorded guard flags:",len(j["guards"]),"true; analytic and Lean verification not implied.")
