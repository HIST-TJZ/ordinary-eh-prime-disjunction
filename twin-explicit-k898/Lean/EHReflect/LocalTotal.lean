import EHReflect.LocalIncome
import EHReflect.LocalFringe

/-! Each orientation uses the same ordinary level and the same reciprocal multiplier. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short SizedLimit

variable {X n m J : ℕ} {o : Mode} {r u : ℝ}

def cost (r u : ℝ) := u*2^21 + u⁻¹ * unitCost 26 (101/50) r

theorem side (hu : 0 < u) (h : PairRoom o X r) (hC : Guard X (101/50))
    (hn : 5*r ≤ Four.width n) (hf : Bills X r n) (hg : Bills X r m)
    (hl : 2 ≤ Four.width n*Real.log X)
    (hp : 2*(1/2-Four.width n/2)+3*r ≤ 1-o.loss-r)
    (hq : 2*(1/2-Four.width m/2)+3*r ≤ 1-o.loss-r) (i j : ℕ) (s : Bool) :
    o.count (board X) (arm X r u (approximant n) (approximant m) i j s) ≤ cost r u := by
  have hi := income h hC hn hf hl hp i j s
  have hj := Marked.income h hC (approx_explicit m) hg.smooth hg.low hg.second
    hg.price hg.limit hg.error hq j i (!s)
  unfold arm
  rw [Mode.count_add]
  simp only [Mode.count_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hi hu.le)
    (mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hu.le))

theorem total (hu : 0 < u) (h : PairRoom o X r) (hC : Guard X (101/50))
    (hn : 5*r ≤ Four.width n) (hm : 5*r ≤ Four.width m) (hf : Bills X r n) (hg : Bills X r m)
    (hl : 2 ≤ Four.width n*Real.log X) (hl' : 2 ≤ Four.width m*Real.log X)
    (hp : 2*(1/2-Four.width n/2)+3*r ≤ 1-o.loss-r)
    (hq : 2*(1/2-Four.width m/2)+3*r ≤ 1-o.loss-r) (hJ : 0 < J) :
    o.count (board X) (pairTail X (bandTop r J/4) (approximant n) (approximant m)) ≤
      8 * dy J * cost r u := by
  obtain ⟨N,hn'⟩ := h.bands.cover
  let F := approximant n
  let G := approximant m
  let A := fun z : ℕ × ℕ => fun Y Z =>
    dy z.1 * dy z.2 * major X r u F G z.1 z.2 Y Z
  have ht : o.count (board X) (pairTail X (bandTop r J/4) F G) ≤
      o.count (board X) (fun Y Z => ∑ z ∈ fringe J N, A z Y Z) :=
    h.stage.allowed.count_mono fun _ _ hY hZ =>
      onFringe hu h.bands hn' hY.residual hZ.residual F G hJ
  rw [Mode.count_sum] at ht
  apply ht.trans
  have hc : 0 ≤ cost r u := add_nonneg (by positivity)
    (mul_nonneg (inv_nonneg.mpr hu.le) (unitNonneg 26 hC h.bands.pos))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fringe_le J N) hc)
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  unfold A
  rw [Mode.count_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (dy_pos _).le (dy_pos _).le)
  unfold major
  by_cases he : z.1 = 0
  · simp only [if_pos he]
    exact side hu h hC hm hg hf hl' hq hp _ _ _
  · simp only [if_neg he]
    exact side hu h hC hn hf hg hl hp hq _ _ _

#print axioms side
#print axioms total

end EHReflect.Resolution.Localize
