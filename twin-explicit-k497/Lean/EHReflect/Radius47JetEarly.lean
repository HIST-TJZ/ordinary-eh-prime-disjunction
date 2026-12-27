import EHReflect.GridProfile
import EHReflect.GridJet

/-! Small residual jet on the actual fixed profiles, from the existing ninth-order tower. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Set Moments Grid Four Mirror Leibniz

theorem transition4 : Jet univ 4 (2^23) Real.smoothTransition :=
  uniform smoothTower (by positivity) fun i hi x =>
    (Grid.new_derivative i (by omega) x).trans (by interval_cases i <;> norm_num [Grid.caps])

theorem approx4 (n : ℕ) (hn : n ≤ 2) :
    Jet (Icc 0 1) 4 (2^51) (approximant n) := by
  have hu := transition4.affine_global (by norm_num : (1:ℝ) ≤ 64)
    (show |-(2^(n+4):ℝ)| ≤ 64 by
      rw [abs_neg,abs_of_nonneg (by positivity)]
      interval_cases n <;> norm_num)
    (2^(n+4)/2-1/2) (Icc 0 1)
  rw [Grid.real_form]
  exact ((Grid.jet_cut (by decide : 4 ≤ 9) Grid.line).mul hu).mono
    (subset_refl _) (by norm_num [productPrice])

theorem mirror4 (n : ℕ) (hn : n ≤ 2) :
    Jet (Icc 0 1) 4 (2^52) (sym n) := by
  have h := approx4 n hn
  have hg : Jet (Icc 0 1) 4 (2^51) (fun x => approximant n (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym n = fun x => (approximant n x+(1/2-x+approximant n (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  rw [hsym]
  exact ((h.add ((Grid.jet_cut (by decide : 4 ≤ 9) Grid.line).add hg)).scale (1/2)).mono
    (subset_refl _) (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)];norm_num)

theorem residual2 {D : ℕ} (hd : 2^81 ≤ D) {F : ℝ → ℝ}
    (h : Jet (Icc 0 1) 4 (2^52) F) :
    Jet (Icc 0 1) 2 (1/2^22) (Grid.miss D F) := by
  have hd' : 8 ≤ D := (by decide : 8 ≤ 2^81).trans hd
  have hx := Grid.miss_jet hd' (by decide : 2 ≤ 8) h
  apply hx.mono (subset_refl _)
  have ht : (2:ℝ)^81 ≤ D := by exact_mod_cast hd
  rw [div_le_iff₀ (by positivity : 0 < (D:ℝ))]
  norm_num
  have hh : (2417851639229258349412352:ℝ) ≤ (D:ℝ) := by exact_mod_cast hd
  linarith only [hh]


#print axioms transition4
#print axioms approx4
#print axioms mirror4
#print axioms residual2
end EHReflect.Resolution.Radius
