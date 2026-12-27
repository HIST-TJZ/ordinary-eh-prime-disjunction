import EHReflect.RadiusD48Raw
import EHReflect.RadiusCorrectionEnergy
import EHReflect.RadiusSharpActualJet
import EHReflect.RadiusTwoScaleUnit

noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Moments Grid Four Mirror Set Weighted

def Energy48 (r : ℕ) (F : ℝ → ℝ) : Prop :=
  (fastD48:ℝ)^2*(∑ n ∈ ranks r, markedMass (n+1) fastD48 (coeffs fastD48 6 F)) <302

structure Jets48 (F : ℝ → ℝ) : Prop where
  h4 : Jet (Icc 0 1) 4 (2^42) F
  h6 : Jet (Icc 0 1) 6 (2^69) F
  h8 : Jet (Icc 0 1) 8 (2^97) F
  h10 : Jet (Icc 0 1) 10 (2^127) F
  h12 : Jet (Icc 0 1) 12 (2^157) F

theorem jets48_left : Jets48 (sym 2) :=
  ⟨mirrorSharp4 2 (by decide),mirrorSharp6 2 (by decide),mirrorSharp8 2 (by decide),
    mirrorSharp10 2 (by decide),mirrorSharp12 2 (by decide)⟩

theorem jets48_right : Jets48 (approximant 0) :=
  ⟨(approxSharp4 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxSharp6 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxSharp8 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxSharp10 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxSharp12 0 (by decide)).mono (subset_refl _) (by norm_num)⟩

def corr48 (k : ℕ) : ℝ := if k=0 then 9/64 else 1/16

theorem correction48_lip {F : ℝ → ℝ} (h : Jets48 F) {i j : ℕ} (hj : j+i<fastD48) :
    |(fastD48:ℝ)*step (step (coeffs fastD48 5 (miss fastD48 F)) i) 1 j| ≤ (1/2)*(i/fastD48) := by
  have hB : ∀ k<5, Bend (restN fastD48 k (miss fastD48 F)) (corr48 k) := by
    intro k hk
    interval_cases k
    · exact jet2_bend ((restN_jet (d:=fastD48) (k:=1) (n:=2) (by decide) (by decide) h.h4).mono
        (subset_refl _) (by norm_num [correctionPrice,fastD48,corr48]))
    · exact jet2_bend ((restN_jet (d:=fastD48) (k:=2) (n:=2) (by decide) (by decide) h.h6).mono
        (subset_refl _) (by norm_num [correctionPrice,fastD48,corr48]))
    · exact jet2_bend ((restN_jet (d:=fastD48) (k:=3) (n:=2) (by decide) (by decide) h.h8).mono
        (subset_refl _) (by norm_num [correctionPrice,fastD48,corr48]))
    · exact jet2_bend ((restN_jet (d:=fastD48) (k:=4) (n:=2) (by decide) (by decide) h.h10).mono
        (subset_refl _) (by norm_num [correctionPrice,fastD48,corr48]))
    · exact jet2_bend ((restN_jet (d:=fastD48) (k:=5) (n:=2) (by decide) (by decide) h.h12).mono
        (subset_refl _) (by norm_num [correctionPrice,fastD48,corr48]))
  have ht := coeffs_step_bound (by decide : 0<fastD48) hB hj
  have hS : (∑ k ∈ range 5, corr48 k) ≤ 1/2 := by norm_num [sum_range_succ,corr48]
  exact ht.trans (mul_le_mul_of_nonneg_right hS (by positivity))

theorem energy48_actual {F : ℝ → ℝ} (h : Jets48 F)
    (hE : mixedEnergy fastD48 (sample fastD48 F)<284) (r : ℕ) : Energy48 r F := by
  have hcorr : mixedEnergy fastD48 (coeffs fastD48 5 (miss fastD48 F)) ≤ (1/2)^2 := by
    apply mixedEnergy_lip (by decide) _ (by norm_num)
    intro i j hj
    exact correction48_lip h hj
  have hc := mixedEnergy_add (D:=fastD48) (sample fastD48 F) (coeffs fastD48 5 (miss fastD48 F))
    (show (0:ℝ)<1/32 by norm_num)
  have ht := (add_le_add (mul_le_mul_of_nonneg_left hE.le (by norm_num : (0:ℝ)≤1+1/32))
    (mul_le_mul_of_nonneg_left hcorr (by norm_num : (0:ℝ)≤1+1/(1/32)))).trans_lt
      (by norm_num : (1+1/32:ℝ)*284+(1+1/(1/32))*(1/2)^2<302)
  have he : mixedEnergy fastD48 (coeffs fastD48 6 F)<302 := hc.trans_lt ht
  exact ((marked_average_bound (D:=fastD48) (by decide) (coeffs fastD48 6 F) r).trans
    (projected_energy fastD48 (coeffs fastD48 6 F))).trans_lt he

theorem energy48_left (r : ℕ) : Energy48 r (sym 2) :=
  energy48_actual jets48_left left_sample_energy48 r

theorem energy48_right (r : ℕ) : Energy48 r (approximant 0) :=
  energy48_actual jets48_right (right_sample_energy48.trans (by norm_num)) r

theorem unit_bound48 {F : ℝ → ℝ} {C : ℝ} (h : Jets48 F) (hb : Bend F C) (hC : C≤1664) (r : ℕ) :
    (fastD48:ℝ)^2*(∑ n ∈ ranks r,unitMass (n+1) fastD48 (coeffs fastD48 6 F)) ≤
      (2:ℝ)^22/fastD48 := by
  have ht := unitMassSum (D:=fastD48) (by decide) (coeffs fastD48 6 F) r (2^11) (by positivity) (fun j hj => by
    have hs := hb.gap (by decide : 0<fastD48) hj
    rw [← change_step] at hs
    have he : (fastD48:ℝ)*step (step (coeffs fastD48 6 F) 1) 1 j =
        (fastD48:ℝ)*step (step (sample fastD48 F) 1) 1 j +
        (fastD48:ℝ)*step (step (coeffs fastD48 5 (miss fastD48 F)) 1) 1 j := by
      simp only [step,coeffs]
      ring
    rw [he]
    refine ((abs_add_le _ _).trans (add_le_add hs ((correction48_lip h hj).trans (by norm_num only [Nat.cast_one]; exact mul_le_of_le_one_left (by positivity) (by norm_num))))).trans ?_
    have hD : (0:ℝ)<fastD48 := by norm_num [fastD48]
    norm_num only [Nat.cast_one] at *
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hC (by positivity : (0:ℝ)≤1/fastD48)) (1/(fastD48:ℝ))).trans
      (by norm_num [fastD48]))
  norm_num at ht ⊢
  exact ht

#print axioms correction48_lip
#print axioms unit_bound48
#print axioms energy48_left
#print axioms energy48_right
end EHReflect.Resolution.Radius
