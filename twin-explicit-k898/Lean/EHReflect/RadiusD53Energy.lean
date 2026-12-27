import EHReflect.RadiusD53Raw
import EHReflect.RadiusCorrectionEnergy
import EHReflect.RadiusJet13
import EHReflect.RadiusTwoScaleUnit

noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Moments Grid Four Mirror Set Weighted

def Energy53 (r : ℕ) (F : ℝ → ℝ) : Prop :=
  (fastD53:ℝ)^2*(∑ n ∈ ranks r, markedMass (n+1) fastD53 (coeffs fastD53 6 F)) <691

structure Jets53 (F : ℝ → ℝ) : Prop where
  h4 : Jet (Icc 0 1) 4 (2^52) F
  h6 : Jet (Icc 0 1) 6 (2^80) F
  h8 : Jet (Icc 0 1) 8 (2^110) F
  h10 : Jet (Icc 0 1) 10 (2^142) F
  h12 : Jet (Icc 0 1) 12 (2^175) F

theorem jets53_left : Jets53 (sym 2) :=
  ⟨mirror4 2 (by decide),mirrorOrder6 2 (by decide),mirrorOrder8 2 (by decide),
    mirrorOrder10 2 (by decide),mirrorOrder12 2 (by decide)⟩

theorem jets53_right : Jets53 (approximant 0) :=
  ⟨(approx4 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxOrder6 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxOrder8 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxOrder10 0 (by decide)).mono (subset_refl _) (by norm_num),
    (approxOrder12 0 (by decide)).mono (subset_refl _) (by norm_num)⟩

def corr53 (k : ℕ) : ℝ := if k=0 then 9/2 else 1/8

theorem correction53_lip {F : ℝ → ℝ} (h : Jets53 F) {i j : ℕ} (hj : j+i<fastD53) :
    |(fastD53:ℝ)*step (step (coeffs fastD53 5 (miss fastD53 F)) i) 1 j| ≤ 5*(i/fastD53) := by
  have hB : ∀ k<5, Bend (restN fastD53 k (miss fastD53 F)) (corr53 k) := by
    intro k hk
    interval_cases k
    · exact jet2_bend ((restN_jet (d:=fastD53) (k:=1) (n:=2) (by decide) (by decide) h.h4).mono
        (subset_refl _) (by norm_num [correctionPrice,fastD53,corr53]))
    · exact jet2_bend ((restN_jet (d:=fastD53) (k:=2) (n:=2) (by decide) (by decide) h.h6).mono
        (subset_refl _) (by norm_num [correctionPrice,fastD53,corr53]))
    · exact jet2_bend ((restN_jet (d:=fastD53) (k:=3) (n:=2) (by decide) (by decide) h.h8).mono
        (subset_refl _) (by norm_num [correctionPrice,fastD53,corr53]))
    · exact jet2_bend ((restN_jet (d:=fastD53) (k:=4) (n:=2) (by decide) (by decide) h.h10).mono
        (subset_refl _) (by norm_num [correctionPrice,fastD53,corr53]))
    · exact jet2_bend ((restN_jet (d:=fastD53) (k:=5) (n:=2) (by decide) (by decide) h.h12).mono
        (subset_refl _) (by norm_num [correctionPrice,fastD53,corr53]))
  have ht := coeffs_step_bound (by decide : 0<fastD53) hB hj
  have hS : (∑ k ∈ range 5, corr53 k) ≤ 5 := by norm_num [sum_range_succ,corr53]
  exact ht.trans (mul_le_mul_of_nonneg_right hS (by positivity))

theorem energy53_actual {F : ℝ → ℝ} (h : Jets53 F)
    (hE : mixedEnergy fastD53 (sample fastD53 F)<450) (r : ℕ) : Energy53 r F := by
  have hcorr : mixedEnergy fastD53 (coeffs fastD53 5 (miss fastD53 F)) ≤ 5^2 := by
    apply mixedEnergy_lip (by decide) _ (by norm_num)
    intro i j hj
    simpa only [one_mul] using correction53_lip h hj
  have hc := mixedEnergy_add (D:=fastD53) (sample fastD53 F) (coeffs fastD53 5 (miss fastD53 F))
    (show (0:ℝ)<1/5 by norm_num)
  have ht := (add_le_add (mul_le_mul_of_nonneg_left hE.le (by norm_num : (0:ℝ)≤1+1/5))
    (mul_le_mul_of_nonneg_left hcorr (by norm_num : (0:ℝ)≤1+1/(1/5)))).trans_lt
      (by norm_num : (1+1/5:ℝ)*450+(1+1/(1/5))*5^2<691)
  have he : mixedEnergy fastD53 (coeffs fastD53 6 F)<691 := hc.trans_lt ht
  exact ((marked_average_bound (D:=fastD53) (by decide) (coeffs fastD53 6 F) r).trans
    (projected_energy fastD53 (coeffs fastD53 6 F))).trans_lt he

theorem energy53_left (r : ℕ) : Energy53 r (sym 2) :=
  energy53_actual jets53_left (left_sample_energy53.trans (by norm_num)) r

theorem energy53_right (r : ℕ) : Energy53 r (approximant 0) :=
  energy53_actual jets53_right right_sample_energy53 r

theorem unit_bound53 {F : ℝ → ℝ} {C : ℝ} (h : Jets53 F) (hb : Bend F C) (hC : C≤1664) (r : ℕ) :
    (fastD53:ℝ)^2*(∑ n ∈ ranks r,unitMass (n+1) fastD53 (coeffs fastD53 6 F)) ≤
      (2:ℝ)^22/fastD53 := by
  have ht := unitMassSum (D:=fastD53) (by decide) (coeffs fastD53 6 F) r (2^11) (by positivity) (fun j hj => by
    have hs := hb.gap (by decide : 0<fastD53) hj
    rw [← change_step] at hs
    have he : (fastD53:ℝ)*step (step (coeffs fastD53 6 F) 1) 1 j =
        (fastD53:ℝ)*step (step (sample fastD53 F) 1) 1 j +
        (fastD53:ℝ)*step (step (coeffs fastD53 5 (miss fastD53 F)) 1) 1 j := by
      simp only [step,coeffs]
      ring
    rw [he]
    refine ((abs_add_le _ _).trans (add_le_add hs (correction53_lip h hj))).trans ?_
    have hD : (0:ℝ)<fastD53 := by norm_num [fastD53]
    norm_num only [Nat.cast_one] at *
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hC (by positivity : (0:ℝ)≤1/fastD53)) (5*(1/(fastD53:ℝ)))).trans
      (by norm_num [fastD53]))
  norm_num at ht ⊢
  exact ht

#print axioms correction53_lip
#print axioms unit_bound53
#print axioms energy53_left
#print axioms energy53_right
end EHReflect.Resolution.Radius
