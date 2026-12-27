import EHReflect.RadiusTriangleMiss
import EHReflect.RadiusResidualTight
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Filter Set MeasureTheory

def correctionTriangle (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (trianglePrice (n+2*k)+1)*correctionTriangle n k

theorem restN_jet_triangle {d k n : ℕ} {B : ℝ} {f : ℝ → ℝ} (hd : 0<d)
    (hN : n+2*k ≤ d+2) (hD : (n+2*k)^2≤d) (hf : Jet (Icc 0 1) (n+2*k) B f) :
    Jet (Icc 0 1) n (correctionTriangle n k * B / (d:ℝ)^k) (restN d k f) := by
  induction k generalizing f B with
  | zero => simpa [restN,correctionTriangle] using hf
  | succ k ih =>
    have hf' : Jet (Icc 0 1) (n+2*k+2) B f := by
      rw [show n+2*(k+1)=n+2*k+2 by omega] at hf
      exact hf
    have hD' : (n+2*k)^2≤d := (Nat.pow_le_pow_left (by omega : n+2*k≤n+2*(k+1)) 2).trans hD
    have ha := miss_jet_triangle hd (by omega : n+2*k≤d) hD' hf'
    have hb := ih (by omega) hD' ha
    rw [restN]
    refine hb.mono (subset_refl _) (le_of_eq ?_)
    rw [correctionTriangle,pow_succ]
    push_cast
    field_simp
    ring
#print axioms restN_jet_triangle
end EHReflect.Grid

namespace EHReflect.Resolution.Radius
open Set Grid Four Leibniz
theorem remN_jet_triangle {d k : ℕ} {f : ℝ→ℝ} {B : ℝ} (hd : 0<d) (hN : 1+2*k≤d+2) (hD : (1+2*k)^2≤d)
    (hf : Jet (Icc 0 1) (1+2*k) B f) :
    Jet (Icc 0 1) 1 (correctionTriangle 1 k*B/(d:ℝ)^k) (remN d k f) := by
  have h := restN_jet_triangle hd hN hD hf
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


#print axioms remN_jet_triangle
end EHReflect.Resolution.Radius
