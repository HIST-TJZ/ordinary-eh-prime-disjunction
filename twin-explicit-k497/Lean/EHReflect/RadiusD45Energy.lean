import EHReflect.RadiusD45Raw
import EHReflect.RadiusCorrectionEnergy
import EHReflect.RadiusJet19Tight
import EHReflect.RadiusCorrectionTriangle
import EHReflect.RadiusTwoScaleUnit

noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Moments Grid Four Mirror Set Weighted

def Energy45 (r : ℕ) (F : ℝ → ℝ) : Prop :=
  (fastD45:ℝ)^2*(∑ n ∈ ranks r, markedMass (n+1) fastD45 (coeffs fastD45 9 F)) <320

structure Jets45 (F : ℝ → ℝ) : Prop where
  h4 : Jet (Icc 0 1) 4 (2^42) F
  h6 : Jet (Icc 0 1) 6 (2^69) F
  h8 : Jet (Icc 0 1) 8 (2^97) F
  h10 : Jet (Icc 0 1) 10 (2^127) F
  h12 : Jet (Icc 0 1) 12 (2^157) F
  h14 : Jet (Icc 0 1) 14 (2^189) F
  h16 : Jet (Icc 0 1) 16 (2^222) F
  h18 : Jet (Icc 0 1) 18 (2^256) F

theorem jets45_left : Jets45 (sym 2) :=
  ⟨mirrorSharp4 2 (by decide),mirrorSharp6 2 (by decide),mirrorSharp8 2 (by decide),
    mirrorSharp10 2 (by decide),mirrorSharp12 2 (by decide),mirrorSharp14 2 (by decide),mirrorSharp16 2 (by decide),mirrorSharp18 2 (by decide)⟩

theorem jets45_right : Jets45 (approximant 0) :=
  ⟨(approxSharp4 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxSharp6 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxSharp8 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxSharp10 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxSharp12 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxSharp14 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxSharp16 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxSharp18 0 (by decide)).mono (subset_refl _) (by norm_num)⟩

def corr45 (k : ℕ) : ℝ := if k=0 then 7/8 else 1/64

theorem correction45_lip {F : ℝ → ℝ} (h : Jets45 F) {i j : ℕ} (hj : j+i<fastD45) :
    |(fastD45:ℝ)*step (step (coeffs fastD45 8 (miss fastD45 F)) i) 1 j| ≤ i/fastD45 := by
  have hB : ∀ k<8, Bend (restN fastD45 k (miss fastD45 F)) (corr45 k) := by
    intro k hk
    interval_cases k
    · exact jet2_bend ((restN_jet_triangle (d:=fastD45) (k:=1) (n:=2) (by decide) (by decide) (by decide) h.h4).mono
        (subset_refl _) (by norm_num [correctionTriangle,trianglePrice,fastD45,corr45]))
    · exact jet2_bend ((restN_jet_triangle (d:=fastD45) (k:=2) (n:=2) (by decide) (by decide) (by decide) h.h6).mono
        (subset_refl _) (by norm_num [correctionTriangle,trianglePrice,fastD45,corr45]))
    · exact jet2_bend ((restN_jet_triangle (d:=fastD45) (k:=3) (n:=2) (by decide) (by decide) (by decide) h.h8).mono
        (subset_refl _) (by norm_num [correctionTriangle,trianglePrice,fastD45,corr45]))
    · exact jet2_bend ((restN_jet_triangle (d:=fastD45) (k:=4) (n:=2) (by decide) (by decide) (by decide) h.h10).mono
        (subset_refl _) (by norm_num [correctionTriangle,trianglePrice,fastD45,corr45]))
    · exact jet2_bend ((restN_jet_triangle (d:=fastD45) (k:=5) (n:=2) (by decide) (by decide) (by decide) h.h12).mono
        (subset_refl _) (by norm_num [correctionTriangle,trianglePrice,fastD45,corr45]))
    · exact jet2_bend ((restN_jet_triangle (d:=fastD45) (k:=6) (n:=2) (by decide) (by decide) (by decide) h.h14).mono
        (subset_refl _) (by norm_num [correctionTriangle,trianglePrice,fastD45,corr45]))
    · exact jet2_bend ((restN_jet_triangle (d:=fastD45) (k:=7) (n:=2) (by decide) (by decide) (by decide) h.h16).mono
        (subset_refl _) (by norm_num [correctionTriangle,trianglePrice,fastD45,corr45]))
    · exact jet2_bend ((restN_jet_triangle (d:=fastD45) (k:=8) (n:=2) (by decide) (by decide) (by decide) h.h18).mono
        (subset_refl _) (by norm_num [correctionTriangle,trianglePrice,fastD45,corr45]))
  have ht := coeffs_step_bound (by decide : 0<fastD45) hB hj
  have hS : (∑ k ∈ range 8, corr45 k) ≤ 1 := by norm_num [sum_range_succ,corr45]
  exact ht.trans ((mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq (one_mul _))

theorem energy45_actual {F : ℝ → ℝ} (h : Jets45 F)
    (hE : mixedEnergy fastD45 (sample fastD45 F)<284) (r : ℕ) : Energy45 r F := by
  have hcorr : mixedEnergy fastD45 (coeffs fastD45 8 (miss fastD45 F)) ≤ 1^2 := by
    apply mixedEnergy_lip (by decide) _ (by norm_num)
    intro i j hj
    simpa only [one_mul] using correction45_lip h hj
  have hc := mixedEnergy_add (D:=fastD45) (sample fastD45 F) (coeffs fastD45 8 (miss fastD45 F))
    (show (0:ℝ)<1/16 by norm_num)
  have ht := (add_le_add (mul_le_mul_of_nonneg_left hE.le (by norm_num : (0:ℝ)≤1+1/16))
    (mul_le_mul_of_nonneg_left hcorr (by norm_num : (0:ℝ)≤1+1/(1/16)))).trans_lt
      (by norm_num : (1+1/16:ℝ)*284+(1+1/(1/16))*1^2<320)
  have he : mixedEnergy fastD45 (coeffs fastD45 9 F)<320 := hc.trans_lt ht
  exact ((marked_average_bound (D:=fastD45) (by decide) (coeffs fastD45 9 F) r).trans
    (projected_energy fastD45 (coeffs fastD45 9 F))).trans_lt he

theorem energy45_left (r : ℕ) : Energy45 r (sym 2) :=
  energy45_actual jets45_left left_sample_energy45 r

theorem energy45_right (r : ℕ) : Energy45 r (approximant 0) :=
  energy45_actual jets45_right (right_sample_energy45.trans (by norm_num)) r

theorem unit_bound45 {F : ℝ → ℝ} {C : ℝ} (h : Jets45 F) (hb : Bend F C) (hC : C≤1664) (r : ℕ) :
    (fastD45:ℝ)^2*(∑ n ∈ ranks r,unitMass (n+1) fastD45 (coeffs fastD45 9 F)) ≤
      (2:ℝ)^22/fastD45 := by
  have ht := unitMassSum (D:=fastD45) (by decide) (coeffs fastD45 9 F) r (2^11) (by positivity) (fun j hj => by
    have hs := hb.gap (by decide : 0<fastD45) hj
    rw [← change_step] at hs
    have he : (fastD45:ℝ)*step (step (coeffs fastD45 9 F) 1) 1 j =
        (fastD45:ℝ)*step (step (sample fastD45 F) 1) 1 j +
        (fastD45:ℝ)*step (step (coeffs fastD45 8 (miss fastD45 F)) 1) 1 j := by
      simp only [step,coeffs]
      ring
    rw [he]
    refine ((abs_add_le _ _).trans (add_le_add hs (correction45_lip h hj))).trans ?_
    have hD : (0:ℝ)<fastD45 := by norm_num [fastD45]
    norm_num only [Nat.cast_one] at *
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hC (by positivity : (0:ℝ)≤1/fastD45)) (1/(fastD45:ℝ))).trans
      (by norm_num [fastD45]))
  norm_num at ht ⊢
  exact ht

#print axioms correction45_lip
#print axioms unit_bound45
#print axioms energy45_left
#print axioms energy45_right
end EHReflect.Resolution.Radius
