import EHReflect.RadiusSlope

/-! The unsymmetrized and reflected profiles have the same curvature cap. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset
open scoped ContDiff

open Grid Four Mirror

theorem from_cost {f : ℝ → ℝ} {B : ℝ} (h : SmoothCost 2 B f) (hu : B ≤ 8192) :
    Bend f 8192 := by
  obtain ⟨_,g,hg,_,p,hp,_,hb⟩ := h
  have he : deriv f = g := funext (fun x => (hg x).deriv)
  have he' : deriv g = p := funext (fun x => (hp x).deriv)
  refine ⟨by rw [he];exact hg,?_⟩
  rw [he]
  exact ⟨by rw [he'];exact hp,fun x hx => by rw [he'];exact (hb x hx.1).trans hu⟩

theorem right_bend : Bend (approximant 0) 8192 :=
  from_cost (Sharp.two 0) (by norm_num [Sharp.second,Four.width,dy])

theorem left_bend : Bend (sym 2) 8192 := by
  let f := approximant 2
  have h : Bend f 8192 := from_cost (Sharp.two 2)
    (by norm_num [Sharp.second,Four.width,dy])
  have hd (x : ℝ) := ((h.first x).add (((hasDerivAt_id' x).const_sub (1/2:ℝ)).add
    ((h.first (1-x)).comp x ((hasDerivAt_id' x).const_sub (1:ℝ))))).const_mul (1/2:ℝ)
  have he : deriv (sym 2) = fun x => (1/2:ℝ) * (deriv f x + (-1 + deriv f (1-x) * -1)) :=
    funext (fun x => (hd x).deriv)
  refine ⟨fun x => by rw [he];exact hd x,?_⟩
  rw [he]
  have hd' (x : ℝ) := ((h.second.1 x).add (((h.second.1 (1-x)).comp x
    ((hasDerivAt_id' x).const_sub (1:ℝ))).mul_const (-1:ℝ) |>.const_add (-1:ℝ))).const_mul (1/2:ℝ)
  refine ⟨fun x => by erw [(hd' x).deriv];exact hd' x,?_⟩
  intro x hx
  erw [(hd' x).deriv]
  have hu := abs_le.mp (h.second.2 x hx)
  have hv := abs_le.mp (h.second.2 (1-x) (by constructor <;> linarith [hx.1,hx.2]))
  apply abs_le.mpr
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

#print axioms from_cost
#print axioms right_bend
#print axioms left_bend

end EHReflect.Resolution.Radius
