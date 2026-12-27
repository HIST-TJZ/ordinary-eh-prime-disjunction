import EHReflect.K91MomentLaw
import Mathlib.Analysis.SpecialFunctions.Exp
noncomputable section
namespace EHReflect
open Finset MeasureTheory Set Filter Topology Moments
open scoped BigOperators

def exp91 (L : ℝ) (x : ℝ) : ℝ := Real.exp (-L*x)
def atom91 (L : ℝ) (x : ℝ) : ℝ := (Real.exp (L*x)-1)^2/x

theorem diffExp91 (L v : ℝ) (l : Parts) :
    diff l (exp91 L) v=exp91 L v * (l.map (fun x=>1-exp91 L x)).prod := by
  induction l generalizing v with
  | nil => simp
  | cons x l ih =>
    rw [diff_cons,ih,ih]
    have h : exp91 L (v+x)=exp91 L v*exp91 L x := by
      unfold exp91
      rw [show -L*(v+x)=-L*v + -L*x by ring,Real.exp_add]
    rw [h,List.map_cons,List.prod_cons]
    ring

theorem expKernel91 (L : ℝ) (l : Parts) :
    Q (exp91 L) l = (l.map (fun x=>1-exp91 L x)).prod := by
  simp [Q,diffExp91,exp91]

theorem expFactor91 (L : ℝ) (l : Parts) :
    Q (exp91 L) l = exp91 L l.sum * (l.map (fun x=>Real.exp (L*x)-1)).prod := by
  rw [expKernel91]
  induction l with
  | nil => simp [exp91]
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons,ih,List.sum_cons,List.map_cons,List.prod_cons]
    unfold exp91
    rw [show -L*(x+l.sum)=-L*x + -L*l.sum by ring,Real.exp_add]
    have he : Real.exp (-L*x)*(Real.exp (L*x)-1)=1-Real.exp (-L*x) := by
      rw [mul_sub,mul_one,← Real.exp_add,show -L*x+L*x=0 by ring,Real.exp_zero]
    rw [← mul_assoc,← mul_assoc]
    calc
      _ = exp91 L l.sum * ((1-exp91 L x)*(l.map (fun x=>Real.exp (L*x)-1)).prod) := by unfold exp91; ring
      _ = _ := by unfold exp91; rw [← he]; ring

theorem expDensity91 {u : ℝ} (hu : 0<u) (L : ℝ) (l : Parts)
    (h : ∀ x∈l, u<x) (hs : l.sum=1) :
      density u l * rankSq (exp91 L) l =
        Real.exp (-2*L) * (l.map (atom91 L)).prod := by
  rw [rankSq,expFactor91,hs]
  have hh : density u l * (l.map (fun x=>Real.exp (L*x)-1)).prod^2 =
      (l.map (atom91 L)).prod := by
    clear hs
    induction l with
    | nil => simp [density]
    | cons x l ih =>
      have hx := h x (by simp)
      have hl : ∀ y∈l,u<y := fun y hy => h y (by simp [hy])
      rw [density_cons,List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,mul_pow]
      rw [show densityAtom u x = 1/x by simp [densityAtom,sieveGate,hx]]
      rw [← ih hl]
      unfold atom91
      ring
  rw [mul_pow,mul_comm (density u l),mul_assoc,mul_comm ((List.map (fun x => Real.exp (L*x)-1) l).prod^2),hh]
  unfold exp91
  rw [← Real.exp_nat_mul]
  congr 1
  ring

#print axioms expDensity91
end EHReflect
