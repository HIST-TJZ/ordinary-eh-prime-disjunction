import EHReflect.GridTail
import EHReflect.GridProfile

/-! One geometric cutoff suffices for all low even lengths. The Bernstein degree and the geometric degree enter additively. -/
noncomputable section
namespace EHReflect.Resolution.Lattice
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

structure Mesh (m z I G q L r a b j : ℕ) : Prop where
  bulk : 1 ≤ m
  window : 1 ≤ z
  ratio : 50*z+2*I=64*m
  high : 9*L+31 ≤ r
  bits : r ≤ 2^a
  degree : L+2*a+7 ≤ G
  data : b+1 ≤ G
  samples : 3 ≤ b
  tail : L+9*(j+4)+136 ≤ 4*b
  fee : L+48 ≤ q
  rankLimit : a+8 ≤ 50*z
  rough : L+10 ≤ 50*z

variable {m z I G q L r a b j n : ℕ}

theorem Mesh.order (h : Mesh m z I G q L r a b j) : 8 ≤ (2:ℕ)^b :=
  le_trans (by decide : 8 ≤ (2:ℕ)^3) (Nat.pow_le_pow_right (by decide) h.samples)

theorem Mesh.size (h : Mesh m z I G q L r a b j) (hn : n < r) :
    Up 2 ((Grid.cost n (Speed.length L a) (2^b):ℕ):ℝ) G := by
  have hg := gradeBound (le_refl L) h.bits (le_refl (L+2*a+6))
  have hm : 1 ≤ Speed.length L a := le_trans (by decide : 1 ≤ 2) (Geo.orderLarge _)
  have ht := Geo.gradeSuffices hn hm
  have hv : Grid.cost n (Speed.length L a) (2^b) ≤ (2:ℕ)^b + 4*Speed.length L a*r := by
    unfold Grid.cost
    omega
  have hu := (up2Pow b).add hg
  have hs : Up 2 (↑((2:ℕ)^b+4*Speed.length L a*r):ℝ) G := by
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    refine hu.raise ?_
    apply le_sub_iff_add_le.mp
    apply max_le <;> have := h.data <;> have := h.degree <;> omega
  exact ⟨le_rfl,Nat.cast_nonneg _,(Nat.cast_le.mpr hv).trans hs.hi⟩

theorem Mesh.close (h : Mesh m z I G q L r a b j) :
    4*((128/(↑((2:ℕ)^b):ℝ))^4*(2^(9*(j+4)+74))) ≤ Four.dy (L+32) := by
  have hu := (up2 128 7 (by norm_num) (by norm_num)).div (down2Pow b)
  have hv := (up2 4 2 (by norm_num) (by norm_num)).mul ((hu.pow 4).mul (up2Pow (9*(j+4)+74)))
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hv.le (downDy (L+32)) (by have := h.tail;norm_num only [Nat.cast_ofNat];omega)

#print axioms Mesh.order
#print axioms Mesh.size
#print axioms Mesh.close
end EHReflect.Resolution.Lattice
