import EHReflect.GridNine

/-! A ninth-order bound on the two actual profiles, including the reflected affine term. Only the unit interval enters the bound. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Four Resolution.Mirror Set

theorem line : Jet (Icc 0 1) 9 1 (fun x => 1/2-x) := by
  have h := Jet.affine (c:=1/2) (Icc 0 1) 9 (by norm_num : |(-1:ℝ)| ≤ 1)
    (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
  simpa only [neg_one_mul,neg_add_eq_sub] using h

theorem real_form (n : ℕ) :
    approximant n = fun x => (1/2-x)*Real.smoothTransition
      (-(2^(n+4))*x+(2^(n+4)/2-1/2)) := by
  have he : width n = 1/2^(n+4) := by
    rw [width,dy,div_pow,one_pow,pow_add]
    ring
  funext x
  have hw := width_pos n
  rw [approximant,profile,turn,location,← mul_assoc,mul_div_cancel₀ _ hw.ne']
  congr 2
  rw [he,one_div (2^(n+4):ℝ),div_inv_eq_mul]
  ring

theorem approx_jet (n : ℕ) :
    Jet (Icc 0 1) 9 (2^(9*(n+4)+73)) (approximant n) := by
  have hu := nine.affine_global (one_le_pow₀ (n:=n+4) (by norm_num : (1:ℝ) ≤ 2))
    (show |-(2^(n+4):ℝ)| ≤ 2^(n+4) by rw [abs_neg,abs_of_pos (by positivity)])
    (2^(n+4)/2-1/2) (Icc 0 1)
  rw [real_form]
  refine (line.mul hu).mono (subset_refl _) (le_of_eq ?_)
  rw [productPrice,pow_add _ _ 73,mul_comm 9 (n+4),pow_mul]
  ring

theorem mirror_jet (n : ℕ) :
    Jet (Icc 0 1) 9 (2^(9*(n+4)+74)) (sym n) := by
  let C : ℝ := 2^(9*(n+4)+73)
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num)
  have h := approx_jet n
  have hg : Jet (Icc 0 1) 9 C (fun x => approximant n (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym n = fun x => (approximant n x+(1/2-x+approximant n (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  rw [hsym]
  refine ((h.add (line.add hg)).scale (1/2)).mono (subset_refl _) ?_
  rw [show 9*(n+4)+74 = 9*(n+4)+73+1 by omega,pow_succ,abs_of_pos (by norm_num : 0 < (1/2:ℝ))]
  change (C+(1+C))*(1/2) ≤ C*2
  linarith only [hC]

#print axioms line
#print axioms real_form
#print axioms approx_jet
#print axioms mirror_jet
end EHReflect.Grid
