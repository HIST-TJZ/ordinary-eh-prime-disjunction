import EHReflect.PowerSigned

/-! All signed short power rows converge to the required main term,
with the same scalar M_b for all ranks and both directions. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments MeasureTheory

variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b D : ℝ} {k : ℕ} {g : Parts → ℝ}

theorem integral_leading (k j : ℕ) (g : Parts → ℝ) (M : ℝ) :
    (∫ t, leading j g t ∂simplex k 1) * M = dual k (mainPower j M) g := by
  rw [← integral_mul_const,dual]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by simp only [leading,mainPower]; ring

namespace PowerDomain

variable (p : PowerDomain o b k D g)
include p

theorem core_limit (he : OrdinaryEH) (j : ℕ) :
    Tendsto (fun X => probe X k (powerCore X j (cutoff b o.loss) g)) atTop
      (𝓝 (∫ t, leading j g t ∂simplex k 1)) := by
  obtain ⟨B,hB⟩ := short_cost j p.span
  have hc : Continuous (leading j g) :=
    p.cont.mul ((slope_cont j).comp firstVal_cont)
  have hf : OnFace (leading j g) := by
    intro t ht
    rw [leading,p.face t ht,zero_mul]
  have ht := top_limit he k hc hf
  have hh := ((pre_ratio.const_mul (70*B)).const_mul D).const_mul ((2:ℝ)^k)
  simp only [mul_zero] at hh
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [window_eventual,hh.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with X hw hl hu
  rw [Real.dist_eq] at hu ⊢
  exact (abs_sub_le _ (probe X k (leading j g ∘ topUp)) _).trans_lt
    ((add_lt_add ((p.core_distance hB hw).trans_lt hl) hu).trans_eq (add_halves ε))

theorem signed_limit (he : OrdinaryEH) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i)) (j : ℕ) :
    Tendsto (fun i => (powerTest j (cutoff b o.loss) b g).observed o (S i) k {1}) u
      (𝓝 (dual k (mainPower j (common u S b)) g)) := by
  obtain ⟨B,hB⟩ := short_cost j p.span
  obtain ⟨_,_,hm⟩ := common_limit u S hS
  have hv := ((p.core_limit he j).comp hS).mul (hm b p.pos p.le).2
  rw [integral_leading] at hv
  let J := powerTest j (cutoff b o.loss) b g
  have ht : ∀ᶠ i in (u : Filter ι), J.ShortTest o (S i) k {1} (b+o.loss) (D*B) :=
    (hS.eventually window_eventual).mono fun _ hw => p.short hB hw.log_pos
  refine Test.observe_limit (J:=fun _ => J) (K:=fun _ => {1}) he p.mode p.slack hS hX ht ?_
  simp only [J,power_value]
  exact hv

#print axioms signed_limit
end PowerDomain
end EHReflect.Arithmetic
