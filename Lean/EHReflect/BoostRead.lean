import EHReflect.DivisorStep
import EHReflect.Boost

/-! The nonnegative sum of squared differences dominates the
original square and gains a factor (a/s)^2 on a small-prime event. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit

def weightAt (X : ℕ) (s : ℝ) (F : ℝ → ℝ) (Y : ℕ) :=
  sieve (Real.log X) (rescale s F) Y

def shieldAt (X : ℕ) (b : ℝ) (Y : ℕ) := (shield b).actual (Real.log X) Y
def boostAt (X : ℕ) (a s : ℝ) (F : ℝ → ℝ) (Y : ℕ) :=
  (boost X a s F).read (Real.log X) Y
def bottom (X Y : ℕ) := least (parts (Real.log X) Y)

variable {X p Y : ℕ} {a s : ℝ} {F : ℝ → ℝ}

theorem boost_single (hm : p ∈ points X a) (hd : p ∣ Y) (s : ℝ) (F : ℝ → ℝ) :
    pulse X a p * (weightAt X s (tilted X s F p) (Y/p))^2 ≤ boostAt X a s F Y := by
  unfold boostAt Batch.read
  have hh (q : ℕ) (_ : q ∈ (boost X a s F).K) :
      0 ≤ if q ∣ Y then (boost X a s F).pay q *
        ((boost X a s F).slot q).actual (Real.log X) (Y/q) else 0 := by
    split
    · exact mul_nonneg (pulse_nn _ _ _) (sq_nonneg _)
    · exact le_rfl
  have he := single_le_sum hh (show p ∈ (boost X a s F).K from hm)
  rw [if_pos hd] at he
  exact he

theorem boost_plain (X Y : ℕ) (a s : ℝ) (F : ℝ → ℝ) :
    (weightAt X s F Y)^2 ≤ boostAt X a s F Y := by
  simpa only [pulse,tilted,if_true,Nat.div_one,one_mul] using
    boost_single (show 1 ∈ points X a from mem_insert_self _ _) (one_dvd Y) s F

theorem boost_nonneg (X Y : ℕ) (a s : ℝ) (F : ℝ → ℝ) :
    0 ≤ boostAt X a s F Y :=
  (sq_nonneg _).trans (boost_plain X Y a s F)

theorem bottom_witness (ha : a < 1) (hy : bottom X Y ≤ a) :
    ∃ p ∈ Y.primeFactors, coord X p ≤ a := by
  have hv : ∀ l : Parts, least l ≤ a → ∃ x ∈ l, x ≤ a := by
    intro l
    induction l with
    | nil => exact fun h => (not_le.mpr ha h).elim
    | cons x l ih =>
      intro h
      rcases min_le_iff.mp h with h|h
      · exact ⟨x,List.mem_cons_self,h⟩
      obtain ⟨t,ht,h₁⟩ := ih h
      exact ⟨t,List.mem_cons_of_mem _ ht,h₁⟩
  obtain ⟨x,hx,hu⟩ := hv (parts (Real.log X) Y) hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact ⟨p,mem_toList.mp hp,hu⟩

theorem boost_gain (hl : 0 < Real.log X) (hs : 0 < s) (ha : 0 < a) (ha' : a < 1)
    (hY : ResidualInt X Y) (hy : bottom X Y ≤ a) (F : ℝ → ℝ) :
    (weightAt X s F Y)^2 ≤ (a/s)^2 * boostAt X a s F Y := by
  obtain ⟨p,hp,hc⟩ := bottom_witness ha' hy
  have hm : p ∈ points X a := mem_insert_of_mem (upto_mem.mpr ⟨hY.primes_mem hp,hc⟩)
  have hh := boost_single hm (Nat.dvd_of_mem_primeFactors hp) s F
  simp only [pulse,tilted,if_neg (Nat.prime_of_mem_primeFactors hp).ne_one] at hh
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (sq_nonneg (a/s)))
  rw [weightAt,scaled_remove hs hY.sq hp hl,mul_pow,← mul_assoc,← mul_pow (a/s) (coord X p/a)]
  rw [show a/s * (coord X p/a) = coord X p/s by field_simp; ring]
  rfl

#print axioms boost_gain
end EHReflect.Arithmetic
