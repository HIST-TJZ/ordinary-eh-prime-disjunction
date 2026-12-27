import EHReflect.SupportConclusion

/-! The larger marked coordinate can pay a halving step at constant cost. -/
noncomputable section
namespace EHReflect.Moments.Balanced
open MeasureTheory Filter Set Topology

variable {f : Parts → ℝ} {b C y D E : ℝ}

theorem two_halves {g : ℝ → ℝ} (hy : 0 ≤ y)
    (hi : IntervalIntegrable (fun u => |g u|) volume 0 y)
    (h₁ : ∀ᵐ u ∂volume.restrict (Ioc 0 (y/2)), |g u| ≤ D)
    (h₂ : ∀ᵐ u ∂volume.restrict (Ioc 0 y), |g u| ≤ E) :
    (∫ u in (0:ℝ)..y, |g u|) ≤ D*(y/2) + E*(y/2) := by
  have hp := show 0 ≤ y/2 by positivity
  have hs := half_le_self hy
  have ha := hi.mono_set (c:=0) (d:=y/2) (by
    rw [uIcc_of_le hp,uIcc_of_le hy]
    exact Icc_subset_Icc le_rfl hs)
  have hb := hi.mono_set (c:=y/2) (d:=y) (by
    rw [uIcc_of_le hs,uIcc_of_le hy]
    exact Icc_subset_Icc hp le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
  apply add_le_add
  · apply (le_abs_self _).trans
    exact integral_limit_ae hp (by simpa only [abs_abs] using h₁)
  · have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a:=y/2) (b:=y) (C:=E) (f:=fun u => |g u|) (by
        rw [uIoc_of_le hs,← ae_restrict_iff' measurableSet_Ioc]
        simpa only [Real.norm_eq_abs,abs_abs] using
          ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hp le_rfl) h₂)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs),show y-y/2=y/2 by ring] at hh
    exact (le_abs_self _).trans hh

def fits (b : ℝ) (N : ℕ) (l : Parts) : Prop :=
  ∃ n m : ℕ, n+m = N ∧ firstVal l ≤ 2^n*b ∧ secondVal l ≤ 2^m*b

def cap (C b : ℝ) (N : ℕ) : ℝ := (2+4*(N:ℝ))*C*b

def valid (f : Parts → ℝ) (b : ℝ) (N : ℕ) (D : ℝ) (l : Parts) :=
  fits b N l → |side (error f) l| ≤ D

theorem swapped (hf : AllTests f) (hs : SymmetricTest f)
    {l : Parts} (hl : 2 ≤ l.length) (hb : inBox l) :
    firstVal (bring 1 l) = secondVal l ∧ secondVal (bring 1 l) = firstVal l ∧
      side (error f) (bring 1 l) = side (error f) l := by
  apply pair_ind hl hb
  intro y hy x hx t ht
  simp [bring,skipAt,firstVal,secondVal,side_exchange hf hs hy hx ht]

theorem increase (hC : 0 ≤ C) (hb : 0 < b) (N : ℕ) : 2*C*b ≤ cap C b N := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hC) hb.le

#print axioms two_halves
#print axioms swapped
#print axioms increase
end EHReflect.Moments.Balanced
