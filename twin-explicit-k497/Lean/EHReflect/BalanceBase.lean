import EHReflect.BalanceSize

/-! Cost conditions for the mixed bound and the separated bulk error. -/
noncomputable section
namespace EHReflect.Resolution.Balance
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

open Geo Speed

variable {L r a d : ℕ} {ρ : ℝ}

def load14 (d : ℕ) := (2:ℝ)^(6130+1:ℕ) / (((2^d:ℕ):ℝ)^14)

structure Good (L r a d : ℕ) : Prop where
  high : 9*L+6100 ≤ r
  bits : r ≤ 2^a
  large : L+a+6104 ≤ d
  price : 6130+16+3*a+2*L+2*r ≤ 14*d
  binary : d ≤ 65536

theorem Good.first (h : Good L r a d) : 0 < r := by have := h.high;omega

theorem Good.ten (h : Good L r a d) : 10 ≤ d := by
  have := h.large
  omega

theorem Good.fee (h : Good L r a d) :
    load14 d*(3*(Speed.length L a:ℝ)^2) < (1/2:ℝ)*evenBudget (scale r) := by
  have hx := (up2Pow (6130+1)).div ((down2Pow d).pow 14)
  have hy := (up2 3 2 (by norm_num) (by norm_num)).mul ((orderBound (L+a+2)).pow 2)
  have hu := (downOne (le_refl (2:ℝ))).div (upBase (le_refl (2:ℝ))) (by norm_num)
  have hv := hu.mul (reserve h.first h.bits)
  rw [load14,Speed.length,Nat.cast_pow,Nat.cast_ofNat]
  apply (hx.mul hy).hi.trans_lt
  exact lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num : (1:ℝ)<2)
    (by have := h.price;norm_num only [Nat.cast_ofNat];omega)) hv.lo

theorem Good.box (h : Good L r a d) : Box (2^d) (Four.dy 1) := by
  have hd := h.ten
  have hg := h.large
  have hl : 1024 ≤ (2:ℕ)^d :=
    le_trans (by decide : 1024 ≤ (2:ℕ)^10) (pow_le_pow_right₀ (by decide) hd)
  have hi : Four.dy 1 < 1 := by norm_num [Four.dy]
  have hy := downDy 1
  have hr : 2*(1+1)*2^(1+1)+2*2^(1+1)+(1+1)+5 ≤ d := by omega
  exact ⟨hl,hi,fromPower hy hd (by omega),fromPower (dyRoom hr) hd le_rfl,
    toPower (upRank hy) hd (by omega),toPower upA hd (by omega),
    toPower upT5.squareCost hd (by omega),toPower upShield hd (by omega),
    toPower (upEven hy) hd (by omega),toPower upOdd hd (by omega)⟩

theorem Good.rough (h : Good L r a d) (hρ : Down 2 ρ (-L)) :
    2*band (bulk (2^d)) ≤ ρ/400 := by
  have v := h.box.smallConst (by norm_num : (0:ℝ) ≤ 400) (by norm_num)
  have w := h.box.smallConst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have u := fromPower hρ h.ten (by have := h.large;omega)
  exact (w.mul h.box.upBand).le (u.div v (by norm_num)) (by decide)

theorem Good.rank (h : Good L r a d) :
    50*changeWidth (bulk (2^d))*(r:ℝ) ≤ 1 := by
  have v := h.box.smallConst (by norm_num : (0:ℝ) ≤ 50) (by norm_num)
  have w := h.box.smallConst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have u := toPower (up2 r a (by positivity) (by exact_mod_cast h.bits)) h.ten (by
    have := h.large;omega)
  exact ((v.mul (h.box.upWidth.add (w.mul h.box.upBand))).mul u).leOne (by decide)

theorem Good.bulkDepth (h : Good L r a d) : Depth (bulk (2^d)) := by
  rw [bulk,← pow_mul]
  exact depth_binary (by have := h.binary;omega)

theorem Good.fineDepth (h : Good L r a d) : Depth (Balance.fineIndex (2^d)) := by
  rw [Balance.fineIndex,← pow_mul]
  exact depth_binary (by have := h.binary;omega)

#print axioms Good.fee
#print axioms Good.box
#print axioms Good.rank
#print axioms Good.bulkDepth
#print axioms Good.fineDepth

end EHReflect.Resolution.Balance
