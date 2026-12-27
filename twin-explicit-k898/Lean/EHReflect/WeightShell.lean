import EHReflect.WeightCell
import EHReflect.WeightPoint

/-! On each even column, the derivative bound supplies two powers of its own minimum. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Geo

variable {L r a n i : ℕ} {x y : Pair → Parts} {b ρ : ℝ} {z : Pair} {F : ℝ → ℝ}

theorem least_one (t : Parts) : least t ≤ 1 := by
  induction t with
  | nil => exact le_rfl
  | cons x t ih => exact (min_le_right x _).trans ih

theorem payCell (h : Regular F) (hxy : Facing x y) (hb : 0 < b) (hb' : b ≤ 1)
    (hy : b ≤ least (y z)) (hi : Four.dy i ≤ least (x z)) (hi' : least (x z) ≤ 2*Four.dy i)
    (hn : (x z).length = n+1) (hr : n < r) (ha : r ≤ 2^a) :
    rankSq F (x z) ≤ cell x y b a n i z := by
  have hp := (hxy z).1
  have hu := (least_ge (Four.dy_le i)).mp hi
  have ht := Speed.lengthCovers (downDy i) ha
  have hv := Speed.probeStrong (r:=r) (M:=Speed.length i a) (by omega) (orderOdd _) hp
    (by omega) (fun t hh => ht.trans (mul_le_mul_of_nonneg_left
      ((half_le_self (Four.dy_pos i).le).trans (hu _ hh)) (Nat.cast_nonneg _)))
  rw [cell,Pi.smul_apply,smul_eq_mul,marked,if_pos hn,square_rough hb hb' hy,mul_one]
  apply (h.cellSq hp hn hi').trans
  have h₀ := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 512 * Four.dy i^2 * 4^n by positivity)
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) (n+1).factorial)]

def cut (ρ : ℝ) (r : ℕ) (x : Pair → Parts) (F : ℝ → ℝ) :=
  (discarded ρ r x).indicator (fun z => rankSq F (x z))

theorem cutNN (ρ : ℝ) (r : ℕ) (x : Pair → Parts) (F : ℝ → ℝ) (z : Pair) :
    0 ≤ cut ρ r x F z := indicator_nonneg (fun _ _ => sq_nonneg _) _

def ranks (r : ℕ) := (range r).filter fun n => Even (n+1)

theorem findCell (h : Regular F) (hxy : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (hb : 0 < b) (hb' : b ≤ ρ) (ha : r ≤ 2^a)
    (hd : z ∈ discarded ρ r x) (hs : |(x z).sum-1| ≤ 1/2) :
    ∃ n ∈ ranks r, ∃ i ∈ range (L+1), rankSq F (x z) ≤ cell x y b a n i z := by
  have hz : (x z).length ≠ 0 := by
    intro he
    rw [List.eq_nil_of_length_eq_zero he,List.sum_nil] at hs
    norm_num at hs
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hz
  obtain ⟨hu,he,hr⟩ := hd
  obtain ⟨i,hi,h₁,h₂⟩ := bandIndex (((upDy L).le hρ le_rfl).trans
    (hu.trans (hxy z).2.1)) (least_one _)
  rw [hn] at he hr
  exact ⟨n,mem_filter.mpr ⟨mem_range.mpr hr,he⟩,i,mem_range.mpr (by omega),
    payCell h hxy hb (hb'.trans hρ') ((hb'.trans hu).trans (hxy z).2.2) h₁ h₂ hn hr ha⟩

#print axioms least_one
#print axioms payCell
#print axioms cutNN
#print axioms findCell
end EHReflect.Resolution.Weighted
