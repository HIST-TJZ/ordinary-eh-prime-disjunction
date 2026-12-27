import EHReflect.K497K1FastInteger
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius
open scoped ContDiff

theorem ranked_grid_bound {F : ℝ→ℝ} (hf : Regular F) {B : ℝ} (hB : 0≤B)
    (hLip : ∀ x y,|deriv F x-deriv F y|≤B*|x-y|)
    {N : ℕ} (hN : 0<N) (lo hi : ℕ→ℤ)
    (hbox : ∀ i<N,∀ x∈Icc (cell N i) (cell N (i+1)),(lo i:ℝ)/Hscale≤deriv F x ∧ deriv F x≤(hi i:ℝ)/Hscale) :
    rankedRef 168 (gap/2) 1 F ≤ (F 0-F 1)^2 +
      ((N:ℝ)*B^2*(1/(N:ℝ))^3/6 + (billFast N lo hi:ℝ)/((Hscale:ℝ)^2*Wscale)) := by
  have hg : Continuous (deriv F) := (contDiff_infty_iff_deriv.mp hf.smooth).2.continuous
  obtain ⟨hInt,hEq⟩ := weighted_triangle hg hB (fun x _ y _=>hLip x y)
  have h := ranked_of_integral hf (half_pos gap_pos) 167 hInt (fun x hx=>⟨?_,le_rfl⟩)
  · rw [hEq] at h
    exact h.trans (add_le_add_left (grid_fast hg hB hLip hN lo hi hbox) _)
  · apply div_nonneg _ hx.1.le
    unfold EHReflect.energy
    exact intervalIntegral.integral_nonneg (sub_nonneg.mpr hx.2.le) (fun _ _=>sq_nonneg _)
#print axioms ranked_grid_bound
end EHReflect.Resolution.K497
