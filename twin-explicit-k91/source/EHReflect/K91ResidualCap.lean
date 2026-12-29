import EHReflect.K91FrozenBand
import EHReflect.FrozenMask91
import EHReflect.K91Numeric57
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set
open Resolution.K91Hybrid
theorem oriented_le_slab91 {β : Type*} {R : Row β Pair} (hp : R.Pos)
    (F : ℝ→ℝ) (b d t tau lam : ℝ) :
    R.eval (fun w=>orientedGate d t tau w*(residualTest F b lam w)^4)≤
      R.eval (fun w=>slabGate d t tau w*(residualTest F b lam w)^4) := by
  apply Row.mono hp
  intro j hj
  let w := R.point j
  change orientedGate d t tau w*(residualTest F b lam w)^4≤_
  by_cases h : w∈orientedActive d t tau
  · have hx : firstVal (first w)∈Ioc d (2*d) := h.1.2
    have hv : firstVal (first w)∈first w := by
      obtain ⟨x,y,z,hl⟩ := List.length_eq_three.mp h.1.1
      simp [firstVal,hl]
    have hs : w∈activeSlab d t tau :=
      ⟨h.1.1,⟨firstVal (first w),hv,hx.1.le,hx.2⟩,h.2.1,h.2.2⟩
    change orientedGate d t tau w*(residualTest F b lam w)^4≤
      slabGate d t tau w*(residualTest F b lam w)^4
    rw [orientedGate,slabGate,indicator_of_mem h,indicator_of_mem hs]
  · rw [orientedGate,indicator_of_not_mem h,zero_mul]
    exact mul_nonneg (slabGate_nn _ _ _ _) (by positivity)
theorem residual_cap91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) (s : Bool)
    (hRef : Mask91.clippedRef tau qH ≤ (5/10^13)/b+32/10^11) :
    ∀ᶠ i in (u:Filter ι),((board (S i)).front s).eval
      (fun w=>orientedGate d t tau w*(residualTest coarse b 20 w)^4)≤(Resolution.K91.RUpper57:ℝ) := by
  have hB : Basic u (fun i=>(board (S i)).front s) first last :=
    Board.front_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s
  have hR := residual_actual he hS hX s (eps:=2/(2:ℝ)^80) (by positivity)
  have hpay : Resolution.Thin57.toll*(85/10)*Mask91.clippedRef tau qH+2/2^80≤(Resolution.K91.RUpper57:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hRef (show 0≤Resolution.Thin57.toll*(85/10) by norm_num [Resolution.Thin57.toll])
    convert add_le_add_right h (2/(2:ℝ)^80) using 1 <;>
      norm_num [Resolution.K91.RUpper57,Resolution.K91.toll57,Resolution.Thin57.toll,b,Resolution.K91.b]
  filter_upwards [hB.pos,hR] with i hp hi
  exact (oriented_le_slab91 hp coarse b d t tau 20).trans (hi.trans hpay)
#print axioms oriented_le_slab91
#print axioms residual_cap91
end EHReflect.Arithmetic.Frozen91
