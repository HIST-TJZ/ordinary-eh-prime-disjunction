import EHReflect.K91ExpKernel
noncomputable section
namespace EHReflect
open Finset
def poly91 (a t : ℝ) : ℝ :=
  let x := 1/2-a
  let z := (t-1/2)/x
  x/2*(1+(z^2-1)/2-z-(21/25)*(z^2-1)^2/8)

def edge91 (a t : ℝ) : ℝ := if t≤a then poly91 a (1-t) else 0
def sym91 (a t : ℝ) : ℝ := poly91 a t-edge91 a t-edge91 a (1-t)

theorem poly_reflection91 (a t : ℝ) (ha : a<1/2) :
    poly91 a t-poly91 a (1-t)=1/2-t := by
  unfold poly91
  dsimp only
  have hx : (1/2:ℝ)-a≠0 := sub_ne_zero.mpr ha.ne'
  rw [show ((1-t:ℝ)-1/2)/(1/2-a) = -( (t-1/2)/(1/2-a)) by ring]
  set z := (t-1/2)/(1/2-a) with hz
  set x := (1/2:ℝ)-a with hxd
  have hh : x*z=t-1/2 := by
    rw [hz,mul_comm,div_mul_cancel₀ _ hx]

  linear_combination -hh

theorem sym_reflection91 (a t : ℝ) (ha : a<1/2) :
    sym91 a t-sym91 a (1-t)=1/2-t := by
  unfold sym91
  rw [show 1-(1-t)=t by ring]
  linarith only [poly_reflection91 a t ha]

theorem sym_affine91 (a t : ℝ) (ha : a<1/2) (ht : t≤a) :
    sym91 a t=1/2-t := by
  unfold sym91 edge91
  rw [if_pos ht,if_neg (by linarith : ¬1-t≤a)]
  linarith only [poly_reflection91 a t ha]

theorem sym_zero91 (a t : ℝ) (ha : a<1/2) (ht : 1-a≤t) :
    sym91 a t=0 := by
  unfold sym91 edge91
  rw [if_neg (by linarith : ¬t≤a),if_pos (by linarith : 1-t≤a),show 1-(1-t)=t by ring]
  ring

theorem poly_end91 (a : ℝ) (ha : a<1/2) : poly91 a (1-a)=0 := by
  unfold poly91
  dsimp only
  rw [show ((1-a:ℝ)-1/2)/(1/2-a)=1 by
    apply (div_eq_iff (sub_ne_zero.mpr ha.ne')).mpr
    ring]
  ring

theorem sym_odd91 (a : ℝ) (ha : a<1/2) (l : Parts) (hs : l.sum=1) (ho : Odd l.length) :
    Q (sym91 a) l = if l.length=1 then 1/2 else 0 := by
  have hr := Q_reflect l (sym91 a)
  rw [hs,ho.neg_one_pow] at hr
  have hd := diff_sub l (sym91 a) (fun v=>sym91 a (1-v)) 0
  rw [show (fun v=>sym91 a v-sym91 a (1-v))=(fun v : ℝ=>1/2-v) from
    funext (fun t=>sym_reflection91 a t ha)] at hd
  unfold Q at hr ⊢
  rw [hr] at hd
  cases l with
  | nil => simp at ho
  | cons x l =>
    cases l with
    | nil =>
      simp only [diff_cons,diff_nil,List.length_cons,List.length_nil] at *
      simp only [List.sum_cons,List.sum_nil,add_zero] at hs
      rw [if_pos trivial]
      linarith
    | cons y l =>
      rw [diff_affine3] at hd
      rw [if_neg (by simp)]
      linarith

theorem QpolyEven91 (a : ℝ) (l : Parts) (hs : l.sum=1) (he : Even l.length) :
    Q (sym91 a) l=Q (poly91 a) l-2*Q (edge91 a) l := by
  have hh := Q_reflect l (edge91 a)
  rw [hs,he.neg_one_pow,one_mul] at hh
  rw [show sym91 a=(fun t=>poly91 a t-edge91 a t-edge91 a (1-t)) from rfl]
  simp only [Q,diff_sub] at hh ⊢
  rw [hh]
  ring

#print axioms QpolyEven91
#print axioms sym_odd91
end EHReflect
