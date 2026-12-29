import EHReflect.WeightShell
import EHReflect.WeightEnergy

/-! Recover the low even square by a finite sum of the proved dyadic prices. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Geo

variable {β : Type*} {R : Row β Pair} {x y : Pair → Parts} {b ρ : ℝ}
  {L r a l : ℕ} {F : ℝ → ℝ}

def mesh (r L : ℕ) := ranks r ×ˢ range (L+1)

theorem total (h : Regular F) (hxy : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (hb : 0 < b) (hb' : b ≤ ρ) (ha : r ≤ 2^a)
    (hr : R.Pos) (hs : Holds R (fun z => |(x z).sum-1| ≤ 1/2)) :
    R.eval (cut ρ r x F) ≤ ∑ p ∈ mesh r L, R.eval (cell x y b a p.1 p.2) := by
  unfold Row.eval
  rw [sum_comm (s:=mesh r L)]
  apply sum_le_sum
  intro j hj
  by_cases hw : R.w j = 0
  · simp only [hw,zero_mul,sum_const_zero,le_refl]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hr j hj)
  have h₀ (p : ℕ × ℕ) (_ : p ∈ mesh r L) := cellNN hxy b a p.1 p.2 (R.point j)
  by_cases hd : R.point j ∈ discarded ρ r x
  · obtain ⟨n,hn,i,hi,he⟩ := findCell h hxy hρ hρ' hb hb' ha hd (hs j hj hw)
    rw [cut,indicator_of_mem hd]
    have hm : (n,i) ∈ mesh r L := mem_product.mpr ⟨hn,hi⟩
    have hx := single_le_sum (f:=fun p : ℕ × ℕ => cell x y b a p.1 p.2 (R.point j)) h₀ hm
    exact he.trans hx
  rw [cut,indicator_of_not_mem hd]
  exact sum_nonneg h₀

theorem netCost (ha : r ≤ 2^a) (hl : L+1 ≤ 2^l) :
    price L * ((mesh r L).card * cellCap L a l) ≤ 1/16 := by
  have hn : (mesh r L).card ≤ 2^(a+l) := by
    rw [mesh,card_product,card_range,pow_add]
    have hd : (ranks r).card ≤ r := (card_filter_le _ _).trans_eq (card_range _)
    exact Nat.mul_le_mul (hd.trans ha) hl
  have ht := up2 (mesh r L).card (a+l) (by positivity) (by exact_mod_cast hn)
  have hu := (up2Pow (L+25)).mul (ht.mul (upDy (L+a+l+29)))
  exact (hu.raise (b:=-4) (by omega)).hi.trans (by norm_num)

theorem collectCost (h : Regular F) (hxy : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (hb : 0 < b) (hb' : b ≤ ρ) (ha : r ≤ 2^a) (hl : L+1 ≤ 2^l)
    (hr : R.Pos) (hs : Holds R (fun z => |(x z).sum-1| ≤ 1/2))
    (he : ∀ p ∈ mesh r L, R.eval (cell x y b a p.1 p.2) ≤ cellCap L a l) :
    price L * R.eval (cut ρ r x F) ≤ 1/16 := by
  have ht := (total h hxy hρ hρ' hb hb' ha hr hs).trans (sum_le_sum he)
  rw [sum_const,nsmul_eq_mul] at ht
  exact (mul_le_mul_of_nonneg_left ht (price_pos L).le).trans (netCost ha hl)

#print axioms total
#print axioms netCost
#print axioms collectCost
end EHReflect.Resolution.Weighted
