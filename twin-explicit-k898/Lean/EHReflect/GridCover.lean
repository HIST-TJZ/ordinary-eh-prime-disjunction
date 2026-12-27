import EHReflect.GridTile

/-! For a discarded even column, pay the polynomial by a single rank test and the residual by the ordinary upper projection. -/
noncomputable section
namespace EHReflect.Resolution.Lattice
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

variable {x y : Pair → Parts} {δ ρ : ℝ} {L a r : ℕ}

theorem cover (hxy : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (hb : 0 < δ) (hb' : δ ≤ ρ) (ha : r ≤ 2^a)
    (d : ℕ) (F : ℝ → ℝ) (z : Pair) (hs : |(x z).sum-1| ≤ 1/2) :
    cut ρ r x F z ≤ (∑ n ∈ ranks r, tile x y δ L a n (Grid.main d F) z) +
      2*Speed.gain ρ (ρ/400) x y (rankSq (Grid.rem d F)) z := by
  have h₀ := fun n (_ : n ∈ ranks r) => tile_nn hxy δ L a n (Grid.main d F) z
  by_cases hd : z ∈ discarded ρ r x
  · have hz : (x z).length ≠ 0 := by
      intro he
      rw [List.eq_nil_of_length_eq_zero he,List.sum_nil] at hs
      norm_num at hs
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hu := hd.1
    have he := hd.2.1
    have hr := hd.2.2
    rw [hn] at he hr
    have hv : n ∈ ranks r := mem_filter.mpr ⟨mem_range.mpr hr,he⟩
    have ht := tile_pays hxy hb hb' hρ hρ' ha (Grid.main d F) hu hn hr
    have hx : z ∈ {w | ρ ≤ least (x w) ∧ ρ/400 ≤ least (y w)} :=
      ⟨hu.trans (hxy z).2.1,by linarith only [hρ.pos,hu,(hxy z).2.2]⟩
    rw [cut,indicator_of_mem hd,Speed.gain,indicator_of_mem hx]
    exact (split d F _).trans (add_le_add (ht.trans (single_le_sum h₀ hv)) le_rfl)
  rw [cut,indicator_of_not_mem hd]
  exact add_nonneg (sum_nonneg h₀) (mul_nonneg (by norm_num)
    (Speed.gain_nn _ _ _ _ (fun _ => sq_nonneg _) _))

theorem row_cover {β : Type*} {R : Row β Pair}
    (hxy : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (hb : 0 < δ) (hb' : δ ≤ ρ) (ha : r ≤ 2^a)
    (hr : R.Pos) (hs : Holds R (fun z => |(x z).sum-1| ≤ 1/2)) (d : ℕ) (F : ℝ → ℝ) :
    R.eval (cut ρ r x F) ≤ (∑ n ∈ ranks r, R.eval (tile x y δ L a n (Grid.main d F))) +
      2 * R.eval (Speed.gain ρ (ρ/400) x y (rankSq (Grid.rem d F))) := by
  unfold Row.eval
  rw [sum_comm (s:=ranks r),mul_sum (s:=R.tab),← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  by_cases hw : R.w j = 0
  · simp only [hw,zero_mul,mul_zero,add_zero,sum_const_zero,le_refl]
  rw [← mul_sum,mul_left_comm 2,← mul_add]
  exact mul_le_mul_of_nonneg_left (cover hxy hρ hρ' hb hb' ha d F _ (hs j hj hw)) (hr j hj)

#print axioms cover
#print axioms row_cover
end EHReflect.Resolution.Lattice
