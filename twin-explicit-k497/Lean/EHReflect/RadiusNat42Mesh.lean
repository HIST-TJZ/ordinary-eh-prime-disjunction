import EHReflect.RadiusSpend
import EHReflect.ABudgetNatInterface

/-! Isolated q47 retention interface. Energy47 is a hypothesis until the
analytic parity/sample/kernel proof is ported to Lean. Not an EH-only proof. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Weighted Separate Coupling Four Mirror

structure MeshNat42 (m z G q L r a j : ℕ) : Prop where
  bulk : 2 ≤ m
  window : 2 ≤ z
  relative : Path.width m ≤ Path.band z
  high : 9*L+31 ≤ r
  bits : r ≤ 2^a
  data : L+1 ≤ G
  samples : 10 ≤ L
  low : L ≤ 81
  cap : a ≤ 10
  tail : L+9*(j+4)+168 ≤ 4*L
  fee : 42 ≤ q
  rankLimit : 50*(Path.width m+2*Path.band z)*((2^a:ℕ):ℝ) ≤ 1
  rough : 2*Path.band z ≤ Four.dy L/400



variable {p m z G q L r a j k J n d : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {F : ℝ → ℝ} {ρ : ℝ} {c : Parts → ℝ}
    {R : ℕ → Row β Pair} {x y : Pair → Parts} {τ : ℝ}

theorem MeshNat42.order (h : MeshNat42 m z G q L r a j) : 8 ≤ (2:ℕ)^L :=
  le_trans (by decide : 8 ≤ (2:ℕ)^3) (Nat.pow_le_pow_right (by decide) (show 3 ≤ L by have := h.samples;omega))

theorem MeshNat42.size (h : MeshNat42 m z G q L r a j) :
    Up 2 ((2*(2:ℕ)^L:ℕ):ℝ) G := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact ((upBase le_rfl).mul (up2Pow L)).raise (by have := h.data; omega)

theorem MeshNat42.close (h : MeshNat42 m z G q L r a j) :
    4*((128/(↑((2:ℕ)^L):ℝ))^4*(2^(9*(j+4)+74))) ≤ Four.dy (L+64) := by
  have hu := (up2 128 7 (by norm_num) (by norm_num)).div (down2Pow L)
  have hv := (up2 4 2 (by norm_num) (by norm_num)).mul ((hu.pow 4).mul (up2Pow (9*(j+4)+74)))
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hv.le (downDy (L+64)) (by have := h.tail;norm_num only [Nat.cast_ofNat];omega)



variable {s : Bool}
theorem MeshNat42.piece (h : MeshNat42 m z G q L r a j)
    (hc : ABudgetNat.Core v T s m z G q a c)
    (hF : Continuous (Grid.main (2^L) F))
    (hn : n ∈ ranks r) :
    spend L a n (2^L) c F ≤
      4*((Four.dy q*(2*(↑((2:ℕ)^L):ℝ)^2))*markedMass (n+1) (2^L) (Grid.coeffs (2^L) 4 F)) := by
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  have hn' := mem_range.mp hn
  obtain ⟨C,hc'⟩ := hc.family
  have hpos : Almost (fun t => 0 ≤ c t) :=
    fun _ => .of_forall (fun t => (hc'.bounds t).1)
  have hu := h.size
  have hm : ∀ w : Word, w.length = n+1 → 0 ∉ w →
      grade w ≤ 2*(2^L) → integralMom c w ≤ Four.dy q := by
    intro w hw hp hg
    refine hc.even (by omega) hp (by rw [hw];exact he)
      ⟨le_rfl,Nat.cast_nonneg _,(Nat.cast_le.mpr hg).trans hu.hi⟩ ?_
    rw [hw]
    exact (Nat.succ_le_of_lt hn').trans h.bits
  have hx := radius_rank (M:=Speed.length L a) hc.basic hpos hm
    (by have := h.order; omega : 0 < (2:ℕ)^L) (Four.dy_pos _).le hF (Grid.main_eq _ _)
  exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ 4/((n+1).factorial:ℝ) by positivity)).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)])

#print axioms MeshNat42.piece
end EHReflect.Resolution.Radius
