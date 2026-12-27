import EHReflect.CutsInsert

/-! Factorial normalization turns total variation into a reciprocal number of cuts. -/
noncomputable section
namespace EHReflect.Moments.Cuts
open Filter Topology MeasureTheory Set Finset


variable {n : ℕ} {C : ℝ} {f : Parts → ℝ} {w : ℝ → ℝ}

theorem unit_volume (n : ℕ) : (n.factorial:ℝ) * (simplex n 1).real Set.univ = 1 := by
  have h := unit_moment (w:=zeros (n+1)) (by simp [zeros])
  rw [integralMom,zeros_weight,zeros_raw] at h
  simpa [unitDensity,integral_const] using h

theorem bound (hn : 0 < n) (hw : Rise w) (hf : ∀ᵐ t ∂simplex n 1, |f t| ≤ C) :
    |average n f w| ≤ 2*C/(n:ℝ) := by
  have h : ∀ᵐ t ∂simplex n 1, ∀ i ∈ range (n+1), |item f i t| ≤ C :=
    (eventually_all_finset _).mpr fun _ hi => ae_bring
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) zero_le_one le_rfl hf
  have hh : ∀ᵐ t ∂simplex n 1, ‖row n f w t‖ ≤ 2*C := by
    filter_upwards [h,simplex_box n (le_refl (1:ℝ))] with t ht hb
    rw [Real.norm_eq_abs]
    exact variation (a:=fun i => w (pos i t)) (v:=fun i => item f i t)
      (hw.mono.comp (pos_mono hb.2)) (fun _ => hw.nn _) (fun _ => hw.le _)
      (fun i hi => ht i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hu := norm_integral_le_of_norm_le_const hh
  rw [Real.norm_eq_abs] at hu
  have h₁ : (n:ℝ) * ((n-1).factorial:ℝ) = n.factorial := by
    cases n with
    | zero => omega
    | succ n => simp [Nat.factorial_succ]
  rw [average,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n-1).factorial)]
  apply (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ (n-1).factorial)).trans
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 2*C*((n:ℝ) * ((n-1).factorial:ℝ) * (simplex n 1).real Set.univ) := by ring
    _ ≤ _ := by rw [h₁,unit_volume,mul_one]

theorem base (hf : AllTests f) (hw : Rise w) :
    average 1 f w = ∫ x in (0:ℝ)..1, w x * pairSkew f x := by
  rw [average,(row_test (n:=1) (hf _) hw).rank_two zero_le_one le_rfl]
  simp [row,edge,pos,item,pairSkew,skipAt]

#print axioms unit_volume
#print axioms bound
#print axioms base

end EHReflect.Moments.Cuts
