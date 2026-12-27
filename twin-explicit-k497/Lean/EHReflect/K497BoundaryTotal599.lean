import EHReflect.K497BoundaryIncome599
import EHReflect.RadiusBoundaryHalf

/-! Each orientation uses the same ordinary level and the same reciprocal multiplier. -/
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short SizedLimit

variable {X J : ℕ} {o : Mode} {u B C w z : ℝ} {F G : ℝ→ℝ}

def wideCost599 (u : ℝ) := (u*389 + u⁻¹ * wideUnit599)/2

theorem sideWide599 (hu : 0<u) (h : PairRoom o X edge) (hC : Guard X (101/50))
    (hf : ShortProfile B 1 w F) (hg : ShortProfile C 1 z G)
    (hmass : ∀ a:ℝ,0<a→a≤1→(∑ p∈points X a,(1/(p:ℝ))*pulse X a p)≤151/100)
    (hslotsF : ∀ a : ℝ,∀ p∈points X a,Test.norm X ((boost X a 1 F).slot p)≤(if p=1 then 2 else 600))
    (hslotsG : ∀ a : ℝ,∀ p∈points X a,Test.norm X ((boost X a 1 G).slot p)≤(if p=1 then 2 else 600))
    (heF : B^2*Test.totalError edge 0 X≤1) (heG : C^2*Test.totalError edge 0 X≤1)
    (hp : 2*w+3*edge≤1-o.loss-edge) (hq : 2*z+3*edge≤1-o.loss-edge)
    (i j : ℕ) (s : Bool) :
    o.count (board X) (Localize.arm X edge u F G i j s)≤2*wideCost599 u := by
  have hi := incomeWide599 h hC hf hmass hslotsF heF hp i j s
  have hj := markedIncomeWide599 h hC hg hslotsG heG hq j i (!s)
  unfold Localize.arm
  rw [Mode.count_add]
  simp only [Mode.count_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hi hu.le)
    (mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hu.le))).trans_eq (by unfold wideCost599;ring)

theorem totalWide599 (hu : 0<u) (h : PairRoom o X edge) (hC : Guard X (101/50))
    (hf : ShortProfile B 1 w F) (hg : ShortProfile C 1 z G)
    (hmass : ∀ a:ℝ,0<a→a≤1→(∑ p∈points X a,(1/(p:ℝ))*pulse X a p)≤151/100)
    (hslotsF : ∀ a : ℝ,∀ p∈points X a,Test.norm X ((boost X a 1 F).slot p)≤(if p=1 then 2 else 600))
    (hslotsG : ∀ a : ℝ,∀ p∈points X a,Test.norm X ((boost X a 1 G).slot p)≤(if p=1 then 2 else 600))
    (heF : B^2*Test.totalError edge 0 X≤1) (heG : C^2*Test.totalError edge 0 X≤1)
    (hp : 2*w+3*edge≤1-o.loss-edge) (hq : 2*z+3*edge≤1-o.loss-edge) (hJ : 0<J) :
    o.count (board X) (pairTail X (bandTop edge J/4) F G)≤8*dy J*wideCost599 u := by
  obtain ⟨N,hn'⟩ := h.bands.cover
  let A := fun z : ℕ × ℕ => fun Y Z =>
    dy z.1 * dy z.2 * (Localize.major X edge u F G z.1 z.2 Y Z/2)
  have ht : o.count (board X) (pairTail X (bandTop edge J/4) F G) ≤
      o.count (board X) (fun Y Z => ∑ z ∈ fringe J N, A z Y Z) :=
    h.stage.allowed.count_mono fun _ _ hY hZ =>
      Localize.onFringeHalf hu h.bands hn' hY.residual hZ.residual F G hJ
  rw [Mode.count_sum] at ht
  apply ht.trans
  have hc : 0 ≤ wideCost599 u := by unfold wideCost599 wideUnit599;have := h.bands.pos;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fringe_le J N) hc)
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  unfold A
  rw [Mode.count_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (dy_pos _).le (dy_pos _).le)
  rw [show (fun Y Z => Localize.major X edge u F G z.1 z.2 Y Z/2) = (fun Y Z => (1/2:ℝ)*Localize.major X edge u F G z.1 z.2 Y Z) by funext;ring,Mode.count_mul]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [← mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul]
  unfold Localize.major
  by_cases he : z.1 = 0
  · simp only [if_pos he]
    exact sideWide599 hu h hC hg hf hmass hslotsG hslotsF heG heF hq hp _ _ _
  · simp only [if_neg he]
    exact sideWide599 hu h hC hf hg hmass hslotsF hslotsG heF heG hp hq _ _ _



#print axioms sideWide599
#print axioms totalWide599
end EHReflect.Resolution.K497
