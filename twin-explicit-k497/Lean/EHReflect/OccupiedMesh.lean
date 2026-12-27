import EHReflect.OccupiedRank
import EHReflect.ThinConclusion

/-! The geometric cutoff does not occur in the degree bound. -/
noncomputable section
namespace EHReflect.Resolution.Occupied
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

structure Mesh (m z I G q L r a b j : ℕ) : Prop where
  bulk : 1 ≤ m
  window : 1 ≤ z
  ratio : 50*z+2*I=64*m
  high : 9*L+31 ≤ r
  bits : r ≤ 2^a
  data : b+1 ≤ G
  samples : 3 ≤ b
  tail : L+9*(j+4)+136 ≤ 4*b
  fee : L+48 ≤ q
  rankLimit : a+8 ≤ 50*z
  rough : L+10 ≤ 50*z

variable {m z I G q L r a b j n : ℕ}

theorem Mesh.order (h : Mesh m z I G q L r a b j) : 8 ≤ (2:ℕ)^b :=
  le_trans (by decide : 8 ≤ (2:ℕ)^3) (Nat.pow_le_pow_right (by decide) h.samples)

theorem Mesh.size (h : Mesh m z I G q L r a b j) :
    Up 2 ((2*(2:ℕ)^b:ℕ):ℝ) G := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact ((upBase le_rfl).mul (up2Pow b)).raise (by have := h.data; omega)

theorem Mesh.close (h : Mesh m z I G q L r a b j) :
    4*((128/(↑((2:ℕ)^b):ℝ))^4*(2^(9*(j+4)+74))) ≤ Four.dy (L+32) := by
  have hu := (up2 128 7 (by norm_num) (by norm_num)).div (down2Pow b)
  have hv := (up2 4 2 (by norm_num) (by norm_num)).mul ((hu.pow 4).mul (up2Pow (9*(j+4)+74)))
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hv.le (downDy (L+32)) (by have := h.tail;norm_num only [Nat.cast_ofNat];omega)

#print axioms Mesh.order
#print axioms Mesh.size
#print axioms Mesh.close
end EHReflect.Resolution.Occupied
