import EHReflect.GridEvent

/-! A free positive tolerance on a finite sum of upper rank estimates. -/
noncomputable section
namespace EHReflect.Resolution.Lattice
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite Speed

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {a c : Pair → Parts} {ρ b A τ D : ℝ} {n : ℕ} {g : Parts → ℝ}

theorem tolerance (h : UpperRanks u R a c b τ A) (hs : unitRows u R a)
    (hp : ∀ᶠ i in (u : Filter ℕ), (R i).Pos) (ha : Facing a c)
    (hA : 0 ≤ A) (hb : 0 < b) (hb' : b ≤ 1) (hd : 0 < b+τ)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hw : b+τ ≤ ρ/200) (hc : Continuous g) (hg : ∀ t, 0 ≤ g t)
    (ht : (∑ n ∈ range (maxRank ρ), natInt n (ρ/2) 1 g) ≤ D) :
    ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ i in (u : Filter ℕ), (R i).eval (gain ρ b a c g) ≤ A/b*D + ε₀ := by
  intro ε₀ hε₀
  let d := maxRank ρ
  let ε := ε₀/(d+1:ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have hx : (d:ℝ)*ε ≤ ε₀ := by
    rw [show (d:ℝ)*ε = d*ε₀/(d+1:ℝ) by unfold ε; ring]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hε₀])
  have he' : ∀ᶠ i in (u : Filter ℕ), ∀ n ∈ range d,
      (R i).eval (piece ρ b a c g n) ≤ A/b * natInt n (ρ/2) 1 g + ε :=
    (eventually_all_finset _).mpr fun n hn =>
      testOne h hs hA hb hd hρ hρ' (rankWidth hρ hρ' hw (mem_range.mp hn)) hc hg ε he
  filter_upwards [hp,hs (1/2) (by norm_num),he'] with i hi hsi hei
  refine (sumPieces hi hsi ha hρ hρ' hb hb' hg).trans ((sum_le_sum hei).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (div_nonneg hA hb.le)) hx

#print axioms tolerance
end EHReflect.Resolution.Lattice
