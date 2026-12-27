import EHReflect.SpeedTest

/-! The same finite-rank tolerance argument now charges the fourth power of the actual opposing profile. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {a c : Pair → Parts} {ρ b A τ D : ℝ} {n : ℕ} {g : Parts → ℝ}

theorem sumPieces {r : Row β Pair} (hr : r.Pos) (hs : Holds r (fun w => |(a w).sum-1| ≤ 1/2))
    (ha : Facing a c) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (hg : ∀ t, 0 ≤ g t) :
    r.eval (gain ρ b a c g) ≤ ∑ n ∈ range (maxRank ρ), r.eval (piece ρ b a c g n) := by
  unfold Row.eval
  rw [sum_comm (s:=range (maxRank ρ))]
  apply sum_le_sum
  intro j hj
  by_cases hw : r.w j = 0
  · simp only [hw,zero_mul,sum_const_zero,le_refl]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (gain_le ha hρ hρ' hb hb' hg _ (hs j hj hw)) (hr j hj)

theorem control (h : UpperRanks u R a c b τ A) (hs : unitRows u R a)
    (hp : ∀ᶠ i in (u : Filter ℕ), (R i).Pos) (ha : Facing a c)
    (hA : 0 ≤ A) (hb : 0 < b) (hb' : b ≤ 1) (hd : 0 < b+τ)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hw : b+τ ≤ ρ/200) (hc : Continuous g) (hg : ∀ t, 0 ≤ g t)
    (ht : (∑ n ∈ range (maxRank ρ), natInt n (ρ/2) 1 g) ≤ D) :
    ∀ᶠ i in (u : Filter ℕ), (R i).eval (gain ρ b a c g) ≤ A/b*D + 1 := by
  let d := maxRank ρ
  let ε := 1/(d+1:ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have hx : (d:ℝ)*ε ≤ 1 := by
    rw [show (d:ℝ)*ε = d/(d+1:ℝ) by unfold ε; ring]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have he' : ∀ᶠ i in (u : Filter ℕ), ∀ n ∈ range d,
      (R i).eval (piece ρ b a c g n) ≤ A/b * natInt n (ρ/2) 1 g + ε :=
    (eventually_all_finset _).mpr fun n hn =>
      testOne h hs hA hb hd hρ hρ' (rankWidth hρ hρ' hw (mem_range.mp hn)) hc hg ε he
  filter_upwards [hp,hs (1/2) (by norm_num),he'] with i hi hsi hei
  refine (sumPieces hi hsi ha hρ hρ' hb hb' hg).trans ((sum_le_sum hei).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (div_nonneg hA hb.le)) hx
theorem fourthSum {F : ℝ → ℝ} {B : ℝ} (hh : SmoothCost 5 B F)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (d : ℕ) :
    (∑ n ∈ range d, natInt n (ρ/2) 1 (testFour F)) ≤ fourthPeak B := by
  have hh' := (explicit_five B).2 (ρ/2) (half_pos hρ) (by linarith only [hρ'])
    1 (by norm_num) le_rfl F hh d
  apply le_trans _ hh'
  unfold costFour rankTotal
  apply sum_le_sum
  intro n _
  apply le_mul_of_one_le_left (natInt_pos (half_pos hρ) n 1 (testFour_nn F))
  unfold rankTilt
  exact one_le_pow₀ (by norm_num)

#print axioms control
#print axioms fourthSum

end EHReflect.Resolution.Speed
