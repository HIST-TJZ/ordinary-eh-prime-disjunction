import EHReflect.DoubleConclusion

/-! Dyadic costs for polynomial removal of the marking factor. The geometric cutoff is odd and may depend on L. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {L r d a : ℕ} {ρ : ℝ}

def order (L : ℕ) := 2^(L+1)+1
def scale (r : ℕ) := 2/(r:ℝ)

theorem orderOdd (L : ℕ) : Odd (order L) := by
  exact ⟨2^L,by rw [order,pow_succ']⟩

theorem orderLarge (L : ℕ) : 2 ≤ order L := by
  have hp : 0 < (2:ℕ)^(L+1) := by positivity
  unfold order
  omega

theorem orderBound (L : ℕ) : Up 2 (order L:ℝ) (L+2) := by
  have hp : 0 < (2:ℕ)^(L+1) := by positivity
  have hv : order L ≤ 2^(L+2) := by rw [order,pow_succ _ (L+1)];omega
  exact (up2 (order L) (L+2) (by positivity) (by exact_mod_cast hv)).raise (by omega)

theorem orderCovers (h : Down 2 ρ (-L)) : 1 ≤ (order L:ℝ)*(ρ/2) := by
  have ht : 2^(L+1) ≤ order L := Nat.le_succ _
  have hd := down2 (order L) (L+1) (by exact_mod_cast ht)
  exact (upOne (le_refl (2:ℝ))).le (hd.mul (h.div (upBase le_rfl) (by norm_num))) (by omega)

theorem scalePos (hr : 0 < r) : 0 < scale r := by unfold scale;positivity

theorem scaleRank (hr : 0 < r) : maxRank (scale r) = r := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [maxRank,scale,show (2:ℝ)/(2/r) = r by field_simp,Nat.ceil_natCast]

theorem reserve (hr : 0 < r) (ha : r ≤ 2^a) :
    Down 2 (evenBudget (scale r)) (-(3+2*(r:ℤ)+a)) := by
  have hv := up2 r a (by positivity) (by exact_mod_cast ha)
  have hw := up2Pow r
  rw [evenBudget,maxMixed,scaleRank hr]
  exact (((up2 8 3 (by norm_num) (by norm_num)).mul (hw.mul hw)).mul hv).inv
    (by positivity) |>.lower (by omega)

theorem fee (hr : 0 < r) (ha : r ≤ 2^a) (hd : 4*r+2*L+a+11 ≤ d) :
    (2/((2^d:ℕ):ℝ))*(3*(order L:ℝ)^2) < (1/4:ℝ)^r * evenBudget (scale r) := by
  have hx := (upBase (le_refl (2:ℝ))).div (down2Pow d)
  have hy := (up2 3 2 (by norm_num) (by norm_num)).mul ((orderBound L).pow 2)
  have hu := (downOne (le_refl (2:ℝ))).div (up2 4 2 (by norm_num) (by norm_num)) (by norm_num)
  have hv := (hu.pow r).mul (reserve hr ha)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply (hx.mul hy).hi.trans_lt
  exact lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num : (1:ℝ)<2)
    (by norm_num only [Nat.cast_ofNat];omega)) hv.lo

structure Choice (L r a d : ℕ) : Prop where
  high : 9*L+6100 ≤ r
  bits : r ≤ 2^a
  grade : 4*(L+4+a)+6100 ≤ d
  price : 4*r+2*L+a+11 ≤ d

theorem Choice.first (h : Choice L r a d) : 0 < r := by have := h.high;omega
theorem Choice.large (h : Choice L r a d) : 6104 ≤ d := by have := h.grade;omega

#print axioms orderCovers
#print axioms scaleRank
#print axioms fee

end EHReflect.Resolution.Geo
