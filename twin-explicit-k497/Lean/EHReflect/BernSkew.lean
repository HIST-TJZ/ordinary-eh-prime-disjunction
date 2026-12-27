import EHReflect.BernL1
import EHReflect.BernMom

/-! Uniform control of every monotone test of the two-coordinate asymmetry. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set Finset

variable {g : Parts → ℝ} {C B : ℝ} {n : ℕ} {w : ℝ → ℝ}

theorem skew_integrable (hg : AllTests g) (hw : Measurable w)
    {A : ℝ} (hA : ∀ x ∈ Icc (0:ℝ) 1, |w x| ≤ A) :
    IntervalIntegrable (fun x => w x * pairSkew g x) volume 0 1 := by
  obtain ⟨B,hB,h⟩ := pairSkew_bd hg
  apply interval_bd (C:=A*B) (hw.mul (pairSkew_meas hg)) _ zero_le_one
  intro x hx
  rw [abs_mul]
  exact mul_le_mul (hA x hx) (h x hx) (abs_nonneg _) ((abs_nonneg _).trans (hA x hx))

theorem skew_continuous (hg : AllTests g) (hw : Continuous w) :
    IntervalIntegrable (fun x => w x * pairSkew g x) volume 0 1 := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hw.continuousOn
  apply skew_integrable hg hw.measurable (A:=A)
  simp only [← Real.norm_eq_abs]
  exact hA

theorem bern_skew (hg : AllTests g) (hw : Rise w)
    (hm : ∀ k ≤ n, |integralMom g [k,n-k]-integralMom g [n-k,k]| ≤ B) :
    |∫ x in (0:ℝ)..1, bernTest n w x * pairSkew g x| ≤ B := by
  have hi (k : Fin (n+1)) (_ : k ∈ (univ : Finset (Fin (n+1)))) :
      IntervalIntegrable (fun x => (w (bernstein.z k) * bernAtom n k x) * pairSkew g x) volume 0 1 :=
    skew_continuous hg (continuous_const.mul (bernAtom_cont _ _))
  simp only [bernTest,sum_mul]
  rw [intervalIntegral.integral_finset_sum
    (f:=fun (k : Fin (n+1)) x => w (bernstein.z k) * bernAtom n k x * pairSkew g x) hi]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh : ∀ k : Fin (n+1), |∫ x in (0:ℝ)..1, (w (bernstein.z k) * bernAtom n k x) * pairSkew g x| ≤
      B / ((n:ℝ)+1) := by
    intro k
    have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    simp only [mul_assoc]
    rw [intervalIntegral.integral_const_mul,skew_identity hg hk,abs_mul,
      abs_div,abs_of_pos (by positivity : (0:ℝ) < n+1)]
    exact (mul_le_mul (hw.abs _) (div_le_div_of_nonneg_right (hm _ hk) (by positivity))
      (by positivity) zero_le_one).trans_eq (one_mul _)
  refine (sum_le_sum (fun k _ => hh k)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  exact mul_div_cancel₀ B (by positivity)

theorem weighted_skew (hg : AllTests g) (hw : Rise w) {a : ℝ} (ha : 0 < a) (hn : 0 < (n:ℝ))
    (hC : 0 ≤ C) (h : Almost (fun t => |g t| ≤ C))
    (hm : ∀ k ≤ n, |integralMom g [k,n-k]-integralMom g [n-k,k]| ≤ B) :
    |∫ x in (0:ℝ)..1, w x * pairSkew g x| ≤ B + 2*C*bernCost a n := by
  have h₁ := skew_integrable hg hw.meas (A:=1) (fun x _ => hw.abs x)
  have h₂ := skew_continuous hg (bernTest_cont n w)
  have h₃ : IntervalIntegrable (fun x => |w x-bernTest n w x|) volume 0 1 :=
    int_abs (hw.mono.intervalIntegrable.sub ((bernTest_cont n w).intervalIntegrable _ _))
  have h₄ := int_abs (h₁.sub h₂)
  have he : |(∫ x in (0:ℝ)..1, w x * pairSkew g x) -
      (∫ x in (0:ℝ)..1, bernTest n w x * pairSkew g x)| ≤ 2*C*bernCost a n := by
    rw [← intervalIntegral.integral_sub h₁ h₂]
    apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (bern_l1 hw ha hn) (show 0 ≤ 2*C by positivity))
    rw [← intervalIntegral.integral_const_mul]
    rw [← int_Ioo zero_le_one,← int_Ioo zero_le_one]
    have h₅ := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h₄
    have h₆ := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (h₃.const_mul (2*C))
    apply integral_mono_ae h₅ h₆
    filter_upwards [pairSkew_ae h] with x hx
    rw [← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h' := bern_skew hg hw hm
  generalize (∫ x in (0:ℝ)..1, w x * pairSkew g x) = X at *
  generalize (∫ x in (0:ℝ)..1, bernTest n w x * pairSkew g x) = Y at *
  have he' := abs_add_le (X-Y) Y
  rw [sub_add_cancel] at he'
  linarith

#print axioms weighted_skew
end EHReflect.Moments
