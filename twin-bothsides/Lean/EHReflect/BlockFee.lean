import EHReflect.WeightedFee

/-! A uniform bound for the total absolute error of any configurations
whose prime supports have a fixed divisor-count multiplicity. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset

variable {α : Type*} {I : Finset α} {U V : α → Finset ℕ} {X m k j q : ℕ} {o : Mode}

theorem Location.upper (h : o.Location X m) : o.rightEnd X m ≤ X :=
  (Nat.le_mul_of_pos_left _ h.pos).trans h.end_bounds.2.2

theorem Location.level_size (h : o.Location X m) (hl : o.level X m k q) : q ∈ Icc 1 X := by
  have h₁ := (hl ∅ (deck_mem.mpr ⟨empty_subset _,by simp⟩)).2
  simp only [Short.val,prod_empty,mul_one] at h₁
  have h₂ := mem_Icc.mp (mem_filter.mp h₁).1
  exact mem_Icc.mpr ⟨h₂.1,h₂.2.trans h.upper⟩

theorem smallTail_nn (X : ℕ) : 0 ≤ smallTail X := by
  unfold smallTail productBudget
  have := logOne_pos X
  positivity

def blockBound (o : Mode) (X m k j : ℕ) :=
  2*o.fees X m k j + 2*o.volume X m*smallTail X*logOne X^(2^(j+1))

theorem Sift.blocks (h : o.Sift X m) (hX : GoodBase (X)) (hw : Window X (pre X))
    (hu : ∀ i ∈ I, U i ∪ V i ⊆ eligible X m) (hd : ∀ i ∈ I, Disjoint (U i) (V i))
    (hf : Fibre I (fun i => Short.val (U i ∪ V i)) j)
    (hl : ∀ i ∈ I, o.level X m k (Short.val (U i ∪ V i))) :
    ∑ i ∈ I, |o.screened X m (U i) (V i) - o.volume X m / tot (U i ∪ V i) *
        smallProduct X| ≤ o.blockBound X m k j := by
  refine (sum_le_sum fun i hi => h.screened_error hX hw (hu i hi) (hd i hi)).trans ?_
  rw [sum_add_distrib,← mul_sum,blockBound]
  apply add_le_add (mul_le_mul_of_nonneg_left (fibre_fee hf hl) (by norm_num))
  have ha := hf.main fun i hi => h.toLocation.level_size (hl i hi)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.toLocation.vol_nn) (smallTail_nn X)))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [val_totient (primes_mono (eligible_primes _ _) (hu i hi))]
  exact le_of_eq (by ring)

#print axioms Sift.blocks
end EHReflect.Arithmetic.Mode
