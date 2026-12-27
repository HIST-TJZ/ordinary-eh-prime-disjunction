import EHReflect.K91NumericBase
noncomputable section
namespace EHReflect.Resolution.K91
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def slabU (j : ℕ) : ℚ := t/(4*d)*2^j
def slabW (j : ℕ) : ℚ := 2*(d+slabU j)
def ceilLog (n : ℕ) : ℕ := Nat.log2 (2*n-1)
def harmTail : ℕ→ℚ
| 0 => 0
| n+1 => harmTail n+1/((n:ℚ)+2)
def phi (r m m2 c : ℚ) : ℚ := r^2+3*r+2+(2*r+3)*m+m2+c*(r+1+m)
def cap3 (N : ℕ) : ℚ :=
  let n := N-7
  let c := 1/3+14/5*(ceilLog N:ℚ)
  let mA := 5/3
  let mB := 29/20+(if n<1000 then harmTail n else 7/10*(ceilLog (n+1):ℚ))
  2*(N:ℚ)^3*(phi 2 mA ((mA+1)^2) c + phi 1 mB ((mB+1)^2) c)
def slabDen (n : ℕ) : ℚ :=
  (1/4)*((n:ℚ)+1)*((n:ℚ)+2)*((n:ℚ)+3)*((n:ℚ)+4)*((n:ℚ)+5)*((n:ℚ)+6)
def slabCoeff (c n : ℕ) : ℚ := 2*cap3 (n+7)*delta/(slabDen n*(5/6)^(6*c))
def slabLow (j c n : ℕ) : ℚ := slabCoeff c n/(d*slabU j)^2
def slabWeighted (j c n : ℕ) : ℚ := slabCoeff c n/(d*slabU j)
def regLow : ℚ := (1547/(3*5040))*delta/(d*(1/64)*(1-2*d-1/64))^2
def regWeighted : ℚ := (1547/(3*5040))*delta/(d*(1/64)*(1-2*d-1/64))
def slabC (j : ℕ) : ℕ := if j=0 then 3 else if j=1 then 3 else if j=2 then 3 else if j=3 then 3 else if j=4 then 3 else if j=5 then 3 else if j=6 then 3 else if j=7 then 3 else if j=8 then 3 else if j=9 then 3 else if j=10 then 3 else if j=11 then 3 else if j=12 then 3 else if j=13 then 3 else if j=14 then 3 else if j=15 then 3 else if j=16 then 3 else if j=17 then 3 else if j=18 then 3 else if j=19 then 3 else if j=20 then 3 else if j=21 then 3 else if j=22 then 3 else if j=23 then 3 else if j=24 then 3 else if j=25 then 3 else if j=26 then 3 else if j=27 then 3 else if j=28 then 3 else if j=29 then 3 else if j=30 then 3 else if j=31 then 3 else if j=32 then 3 else if j=33 then 3 else if j=34 then 3 else if j=35 then 3 else if j=36 then 3 else if j=37 then 3 else if j=38 then 3 else if j=39 then 3 else if j=40 then 3 else if j=41 then 3 else if j=42 then 3 else if j=43 then 3 else if j=44 then 3 else if j=45 then 3 else if j=46 then 3 else if j=47 then 3 else if j=48 then 3 else if j=49 then 3 else if j=50 then 3 else if j=51 then 3 else 0
def slabN (j : ℕ) : ℕ := if j=0 then 824632147970 else if j=1 then 824630575115 else if j=2 then 824627429423 else if j=3 then 824621138111 else if j=4 then 824608555775 else if j=5 then 824583392255 else if j=6 then 824533069822 else if j=7 then 824432443380 else if j=8 then 824231264160 else if j=9 then 823829200128 else if j=10 then 823026247691 else if j=11 then 821425029311 else if j=12 then 818241211368 else if j=13 then 811947048203 else if j=14 then 799644820200 else if j=15 then 776125854900 else if j=16 then 733007751850 else if j=17 then 659706976665 else if j=18 then 549755813888 else if j=19 then 412316860416 else if j=20 then 274877906944 else if j=21 then 164926744166 else if j=22 then 91625968981 else if j=23 then 48507865931 else if j=24 then 24988900631 else if j=25 then 12686672628 else if j=26 then 6392509463 else if j=27 then 3208691520 else if j=28 then 1607473140 else if j=29 then 804520703 else if j=30 then 402456671 else if j=31 then 201277451 else if j=32 then 100651009 else if j=33 then 50328576 else if j=34 then 25165056 else if j=35 then 12582720 else if j=36 then 6291408 else if j=37 then 3145716 else if j=38 then 1572861 else if j=39 then 786431 else if j=40 then 393215 else if j=41 then 196607 else if j=42 then 98303 else if j=43 then 49151 else if j=44 then 24575 else if j=45 then 12287 else if j=46 then 6143 else if j=47 then 3071 else if j=48 then 1535 else if j=49 then 767 else if j=50 then 383 else if j=51 then 191 else 0
def slabLR (j : ℕ) : ℕ := if j=0 then 32016050 else if j=1 then 8004059 else if j=2 then 2001038 else if j=3 then 500271 else if j=4 then 125074 else if j=5 then 31272 else if j=6 then 7820 else if j=7 then 1956 else if j=8 then 490 else if j=9 then 123 else if j=10 then 31 else if j=11 then 8 else if j=12 then 2 else if j=13 then 1 else if j=14 then 1 else if j=15 then 1 else if j=16 then 1 else if j=17 then 1 else if j=18 then 1 else if j=19 then 1 else if j=20 then 1 else if j=21 then 1 else if j=22 then 1 else if j=23 then 1 else if j=24 then 1 else if j=25 then 1 else if j=26 then 1 else if j=27 then 1 else if j=28 then 1 else if j=29 then 1 else if j=30 then 1 else if j=31 then 1 else if j=32 then 1 else if j=33 then 1 else if j=34 then 2 else if j=35 then 4 else if j=36 then 7 else if j=37 then 12 else if j=38 then 21 else if j=39 then 39 else if j=40 then 72 else if j=41 then 131 else if j=42 then 240 else if j=43 then 438 else if j=44 then 796 else if j=45 then 1440 else if j=46 then 2589 else if j=47 then 4628 else if j=48 then 8219 else if j=49 then 13521 else if j=50 then 23592 else if j=51 then 40852 else 0
def slabJR (j : ℕ) : ℕ := if j=0 then 1 else if j=1 then 1 else if j=2 then 1 else if j=3 then 1 else if j=4 then 1 else if j=5 then 1 else if j=6 then 1 else if j=7 then 1 else if j=8 then 1 else if j=9 then 1 else if j=10 then 1 else if j=11 then 1 else if j=12 then 1 else if j=13 then 1 else if j=14 then 1 else if j=15 then 1 else if j=16 then 1 else if j=17 then 1 else if j=18 then 1 else if j=19 then 1 else if j=20 then 1 else if j=21 then 1 else if j=22 then 1 else if j=23 then 1 else if j=24 then 1 else if j=25 then 1 else if j=26 then 1 else if j=27 then 1 else if j=28 then 1 else if j=29 then 1 else if j=30 then 1 else if j=31 then 1 else if j=32 then 1 else if j=33 then 1 else if j=34 then 1 else if j=35 then 1 else if j=36 then 1 else if j=37 then 1 else if j=38 then 1 else if j=39 then 2 else if j=40 then 5 else if j=41 then 19 else if j=42 then 67 else if j=43 then 244 else if j=44 then 884 else if j=45 then 3196 else if j=46 then 11496 else if j=47 then 41102 else if j=48 then 145994 else if j=49 then 480336 else if j=50 then 1676272 else if j=51 then 5805345 else 0

theorem regLow_upper : regLow≤(42454:ℚ)/10^24 := by decide +kernel
theorem regWeighted_upper : regWeighted≤(11877472:ℚ)/10^40 := by decide +kernel
theorem slab_start : slabU 0=t/(4*d) := by simp [slabU]
theorem slab_end : slabU 52=1/64 := by decide +kernel
theorem slab_step (j : ℕ) : slabU (j+1)=2*slabU j := by unfold slabU;rw [pow_succ];ring
end EHReflect.Resolution.K91
