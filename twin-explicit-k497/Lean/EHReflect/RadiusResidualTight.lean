import EHReflect.RadiusSharpActualJet
import EHReflect.RadiusCorrectionN
import EHReflect.RadiusFastGlue
noncomputable section
namespace EHReflect.Resolution.Radius
open Set Grid Four Leibniz
theorem remN_jet_tight {d k : ℕ} {f : ℝ→ℝ} {B : ℝ} (hd : 0<d) (hN : 1+2*k≤d+2)
    (hf : Jet (Icc 0 1) (1+2*k) B f) :
    Jet (Icc 0 1) 1 (correctionPrice 1 k*B/(d:ℝ)^k) (remN d k f) := by
  have h := restN_jet hd hN hf
  have hg : Jet (Icc 0 1) 1 2 (fun x => Real.smoothTransition (2-x)) := by
    have ha := (Leibniz.precise 1 (by decide)).affine_global (le_refl 1)
      (by norm_num : |(-1:ℝ)| ≤ 1) 2 (Icc 0 1)
    simpa only [Leibniz.quotCap,one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using ha
  have hprod : Jet (Icc 0 1) 1 _ (remN d k f) := h.mul hg
  have he (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : remN d k f x=restN d k f x := by
    rw [remN,Real.smoothTransition.one_of_one_le (by linarith [hx.2]),mul_one]
  have he' (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : deriv (remN d k f) x=deriv (restN d k f) x := by
    have hcut := (smoothTower 0 (2-x)).comp x ((hasDerivAt_id' x).const_sub 2)
    have ht : HasDerivAt (fun x : ℝ => Real.smoothTransition (2-x)) 0 x := by
      convert hcut using 1
      change 0 = deriv Real.smoothTransition (2-x) * (-1)
      rw [(flat_right _ (by linarith [hx.2])).1,zero_mul]
    have hp := (h.next.1 x).mul ht
    change deriv (remN d k f) x = _
    rw [show remN d k f = fun x => restN d k f x * Real.smoothTransition (2-x) from rfl,hp.deriv]
    rw [Real.smoothTransition.one_of_one_le (by linarith [hx.2]),mul_one,mul_zero,add_zero]
  refine ⟨h.nn,fun x hx => by rw [he x hx];exact h.bound x hx,_,hprod.next.1,?_⟩
  exact ⟨h.nn,fun x hx => by rw [he' x hx];exact h.next.2.bound x hx,hprod.next.2.cont⟩

theorem approxSharp13tight (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 13 ((7/8:ℝ)*2^172) (approximant j) := by
  apply uniformOn (approxTower j) (by norm_num)
  intro i hi x hx
  cases i with
  | zero => exact (approx_zero_bound j x hx).trans (by norm_num)
  | succ k =>
    by_cases hk : k=0
    · subst k;exact (approx_first_bound j x).trans (by norm_num)
    have hh := approx_high_bound j k hj (by omega) (by omega) x
    refine hh.trans ?_
    have hk1 : 1≤k := by omega
    have hk2 : k≤12 := by omega
    interval_cases k <;>norm_num [caps13]

theorem mirrorSharp13tight (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 13 (2^172) (Mirror.sym j) := by
  have h := approxSharp13tight j hj
  have hg : Jet (Icc 0 1) 13 ((7/8:ℝ)*2^172) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : Mirror.sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  rw [hsym]
  exact ((h.add (lineOrder13.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])
#print axioms remN_jet_tight
#print axioms mirrorSharp13tight
end EHReflect.Resolution.Radius
