import EHReflect.RadiusRank
import EHReflect.RadiusProfile

/-! Choose the polynomial degree as the reciprocal roughness bound. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

structure Mesh (m z I G q L r a j : ℕ) : Prop where
  bulk : 1 ≤ m
  window : 1 ≤ z
  ratio : 50*z+2*I=64*m
  high : 9*L+31 ≤ r
  bits : r ≤ 2^a
  data : L+1 ≤ G
  samples : 10 ≤ L
  low : L ≤ 81
  cap : a ≤ 10
  tail : L+9*(j+4)+168 ≤ 4*L
  fee : 71 ≤ q
  rankLimit : a+8 ≤ 50*z
  rough : L+10 ≤ 50*z

variable {m z I G q L r a j n : ℕ}

theorem Mesh.order (h : Mesh m z I G q L r a j) : 8 ≤ (2:ℕ)^L :=
  le_trans (by decide : 8 ≤ (2:ℕ)^3) (Nat.pow_le_pow_right (by decide) (show 3 ≤ L by have := h.samples;omega))

theorem Mesh.size (h : Mesh m z I G q L r a j) :
    Up 2 ((2*(2:ℕ)^L:ℕ):ℝ) G := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact ((upBase le_rfl).mul (up2Pow L)).raise (by have := h.data; omega)

theorem Mesh.close (h : Mesh m z I G q L r a j) :
    4*((128/(↑((2:ℕ)^L):ℝ))^4*(2^(9*(j+4)+74))) ≤ Four.dy (L+64) := by
  have hu := (up2 128 7 (by norm_num) (by norm_num)).div (down2Pow L)
  have hv := (up2 4 2 (by norm_num) (by norm_num)).mul ((hu.pow 4).mul (up2Pow (9*(j+4)+74)))
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hv.le (downDy (L+64)) (by have := h.tail;norm_num only [Nat.cast_ofNat];omega)


theorem half_block (h : Mesh m z I G q L r a j) : 2^(L-9)*512 = (2:ℕ)^L := by
  rw [show 512=(2:ℕ)^9 by decide,← pow_add,Nat.sub_add_cancel (by have := h.samples;omega)]

theorem grid_minimum (h : Mesh m z I G q L r a j) : 2 ≤ (2:ℕ)^L :=
  le_trans (by decide) h.order

#print axioms Mesh.order
#print axioms Mesh.size
#print axioms Mesh.close
#print axioms half_block
#print axioms grid_minimum

end EHReflect.Resolution.Radius
