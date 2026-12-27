import EHReflect.RadiusJet19
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Set Moments Grid Four Mirror Leibniz
theorem approxSharp19tight (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 19 ((3/4:ℝ)*2^272) (approximant j) := by
  apply uniformOn (approxTower j) (by norm_num)
  intro i hi x hx
  cases i with
  | zero => exact (approx_zero_bound j x hx).trans (by norm_num)
  | succ k =>
    by_cases hk : k=0
    · subst k;exact (approx_first_bound j x).trans (by norm_num)
    have hh := approx_high_bound19 j k hj (by omega) (by omega) x
    refine hh.trans ?_
    have hk1 : 1≤k := by omega
    have hk2 : k≤18 := by omega
    interval_cases k <;>norm_num [caps19]

theorem mirrorSharp19tight (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 19 (2^272) (sym j) := by
  have h := approxSharp19tight j hj
  have hg : Jet (Icc 0 1) 19 ((3/4:ℝ)*2^272) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  have hline : Jet (Icc 0 1) 19 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 19 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  rw [hsym]
  exact ((h.add (hline.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])



#print axioms mirrorSharp19tight
end EHReflect.Resolution.Radius
