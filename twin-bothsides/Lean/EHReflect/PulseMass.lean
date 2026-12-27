import EHReflect.RankUpper

/-! A prime mark paid by its squared logarithm costs at most two,
uniformly down to the smallest prime beyond the pre-sieve. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology

variable {X p : ℕ} {a : ℝ}

theorem upto_mem : p ∈ upto X a ↔ p ∈ primes X ∧ coord X p ≤ a := mem_filter

theorem cum_le (hl : 0 < Real.log X) (ha : 0 ≤ a) : cum X a ≤ 2*a := by
  have h₁ : Primes (upto X a) :=
    fun p hp => prime_large X (pre X) p (upto_mem.mp hp).1
  have h₂ : ∀ p ∈ upto X a, p ≤ threshold X a :=
    fun p hp => (threshold_mem (h₁ p hp).pos hl).mpr (upto_mem.mp hp).2
  have h₃ := prime_log_le h₁ h₂
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ hl).mpr
    (h₃.trans (by linarith only [(threshold_log X ha).1] :
      2*Real.log (threshold X a) ≤ 2*a*Real.log X)))
  rw [cum,sum_div]
  apply sum_congr rfl
  intro p _
  unfold primeWt coord part
  ring

theorem pulse_mass (hl : 0 < Real.log X) (ha : 0 < a) :
    ∑ p ∈ upto X a, (1/(p:ℝ))*(coord X p/a)^2 ≤ 2 := by
  apply le_trans _ ((div_le_iff₀ ha).mpr (cum_le hl ha.le) : cum X a/a ≤ 2)
  rw [cum,sum_div]
  apply sum_le_sum
  intro p hp
  obtain ⟨ht,hu⟩ := upto_mem.mp hp
  rw [primeWt,mul_div_assoc]
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (div_nonneg (coord_range hl ht).1.le ha.le) ((div_le_one ha).mpr hu))
    (by positivity)

def pulse (X : ℕ) (a : ℝ) (p : ℕ) := if p = 1 then 1 else (coord X p/a)^2
def points (X : ℕ) (a : ℝ) := insert 1 (upto X a)

theorem pulse_nn (X : ℕ) (a : ℝ) (p : ℕ) : 0 ≤ pulse X a p := by
  rw [pulse]
  split <;> positivity

theorem points_subset (X : ℕ) (a : ℝ) : points X a ⊆ insert 1 (primes X) :=
  insert_subset_insert 1 (filter_subset _ _)

theorem pulse_coords (hl : 0 < Real.log X) (ha : 0 < a) (hp : p ∈ points X a) :
    pulse X a p ≤ 1 ∧ coord X p ≤ a := by
  rcases mem_insert.mp hp with rfl|h
  · simp [pulse,coord,ha.le]
  obtain ⟨ht,hu⟩ := upto_mem.mp h
  rw [pulse,if_neg (prime_large X (pre X) p ht).ne_one]
  exact ⟨pow_le_one₀ (div_nonneg (coord_range hl ht).1.le ha.le) ((div_le_one ha).mpr hu),hu⟩

theorem point_mass (hl : 0 < Real.log X) (ha : 0 < a) :
    ∑ p ∈ points X a, (1/(p:ℝ))*pulse X a p ≤ 3 := by
  have hn : 1 ∉ upto X a :=
    fun h => (prime_large X (pre X) 1 (upto_mem.mp h).1).ne_one rfl
  rw [points,sum_insert hn]
  have he (p : ℕ) (hp : p ∈ upto X a) : pulse X a p = (coord X p/a)^2 :=
    if_neg (prime_large X (pre X) p (upto_mem.mp hp).1).ne_one
  have hh := pulse_mass hl ha
  have hh' : ∑ p ∈ upto X a, (1/(p:ℝ))*pulse X a p ≤ 2 :=
    (sum_congr (Eq.refl (upto X a)) (fun (p : ℕ) hp => congrArg ((1/(p:ℝ)) * ·) (he p hp))).le.trans hh
  rw [pulse,if_pos rfl,Nat.cast_one]
  linarith only [hh']

#print axioms point_mass
end EHReflect.Arithmetic
