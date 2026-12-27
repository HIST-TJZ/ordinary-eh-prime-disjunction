import EHReflect.GeoBasic

/-! Parameter costs for all low ranks at once, including a common carrier that now has depth linear in L. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {L r d a : ℕ} {ρ : ℝ}

def expense (M r : ℕ) := (16*((4*M*r:ℕ):ℝ)^4+2500)*Completion.budget numericRates.A

theorem costPower (h : r ≤ 2^a) :
    Up 2 (expense (order L) r) (4*((L:ℤ)+4+a)+6100) := by
  have hu := (up2 4 2 (by norm_num) (by norm_num)).mul (orderBound L)
  have hv := hu.mul (up2 r a (by positivity) (by exact_mod_cast h))
  have hj := (up2 16 4 (by norm_num) (by norm_num)).mul (hv.pow 4)
  have hi := (hj.add (up2 2500 12 (by norm_num) (by norm_num))).mul upBudget
  rw [expense,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact hi.raise (by omega)

theorem Choice.ten (h : Choice L r a d) : 10 ≤ d := by have := h.large;omega

theorem Choice.box (h : Choice L r a d) : Box (2^d) (Four.dy 1) := by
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

theorem Choice.rough (h : Choice L r a d) (hρ : Down 2 ρ (-L)) :
    2*band (bulk (2^d)) ≤ ρ/400 := by
  have v := h.box.smallConst (by norm_num : (0:ℝ) ≤ 400) (by norm_num)
  have w := h.box.smallConst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have u := fromPower hρ h.ten (by have := h.grade;omega)
  exact (w.mul h.box.upBand).le (u.div v (by norm_num)) (by decide)

theorem Choice.rank (h : Choice L r a d) :
    50*changeWidth (bulk (2^d))*(r:ℝ) ≤ 1 := by
  have v := h.box.smallConst (by norm_num : (0:ℝ) ≤ 50) (by norm_num)
  have w := h.box.smallConst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have u := toPower (up2 r a (by positivity) (by exact_mod_cast h.bits)) h.ten (by
    have := h.grade;omega)
  exact ((v.mul (h.box.upWidth.add (w.mul h.box.upBand))).mul u).leOne (by decide)

theorem Choice.moment (h : Choice L r a d) :
    expense (order L) r * rad (bulk (2^d)) ≤ 1/((2^d:ℕ):ℝ) := by
  have u := toPower (costPower (L:=L) h.bits) h.ten (by have := h.grade;omega)
  exact (u.mul (h.box.upRad 2)).le
    ((downOne h.box.base).div (upBase h.box.base) (basePos h.box.base)) (by decide)

theorem Choice.transfer (h : Choice L r a d) :
    let z := (2:ℕ)^d
    plain numericRates (bulk z) (fineIndex z) (thread z) (threshold z) (Opposite.sieve z) (height z)
      ≤ 1/(z:ℝ) * switchWindow (band (bulk z)) := by
  intro z
  have v := (downOne h.box.base).div (upBase h.box.base) (basePos h.box.base)
  exact (upPlain h.box).le (v.mul h.box.downWindow) (by decide)

#print axioms costPower
#print axioms Choice.box
#print axioms Choice.rank
#print axioms Choice.moment
#print axioms Choice.transfer

end EHReflect.Resolution.Geo
