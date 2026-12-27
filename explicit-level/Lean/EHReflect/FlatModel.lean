import EHReflect.FlatVolume

/-! Main term with a free product denominator. The coefficients of
the configurations may have either sign and depend on X and m. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset

def modelCost (δ : ℝ) (j X : ℕ) :=
  bandCost (stride δ) j X + logOne X * (1/pre X) * logOne X ^ (2^(j+1))

theorem modelCost_nn (δ : ℝ) (j X : ℕ) : 0 ≤ modelCost δ j X := by
  have := bandCost_nn (stride δ) j X
  have := logOne_pos X
  unfold modelCost
  positivity

theorem ordinary_model (he : OrdinaryEH) (δ : ℝ) (j : ℕ) :
    Rapid (modelCost δ j) :=
  (ordinary_band he δ j).plus ((Slow.log.times Rapid.preInv).mul (Slow.log.pow _))

variable {α : Type*} {I : Finset α} {U V : α → Finset ℕ} {X m j : ℕ} {o : Mode} {δ : ℝ}

structure Config (I : Finset α) (U V : α → Finset ℕ) (o : Mode) (X m j : ℕ) (δ : ℝ) :
    Prop where
  clean : ∀ i ∈ I, U i ∪ V i ⊆ eligible X m
  apart : ∀ i ∈ I, Disjoint (U i) (V i)
  reps : Fibre I (fun i => Short.val (U i ∪ V i)) j
  fits : ∀ i ∈ I, Real.log (Short.val (U i ∪ V i)) ≤ (1-o.loss-δ) * Real.log X

theorem Room.model (h : o.Room X m δ) (c : Config I U V o X m j δ) :
    ∑ i ∈ I, |o.screened X m (U i) (V i) - normalVolume X m *
        (1/Short.val (U i ∪ V i))| ≤ modelCost δ j X * (X/m) := by
  have hc := h.blocks c.clean c.apart c.reps c.fits
  have hf (i) (hi : i ∈ I) : Short.val (U i ∪ V i) ∈ Icc 1 X := h.toLocation.level_size
    (h.paid (val_pos (primes_mono (eligible_primes _ _) (c.clean i hi))) (c.fits i hi))
  have ha := c.reps.main hf
  refine (sum_le_sum fun i _ => abs_sub_le _ (o.volume X m / tot (U i ∪ V i) *
    smallProduct X) _).trans ?_
  rw [sum_add_distrib,modelCost,add_mul]
  apply add_le_add hc
  have hn := logOne_pos X
  rw [mul_right_comm (logOne X * (1/(pre X:ℝ))),mul_comm _ ((X:ℝ)/m),← mul_assoc ((X:ℝ)/m)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [val_totient (primes_mono (eligible_primes _ _) (c.clean i hi))]
  exact h.toBand.flatten_den (c.clean i hi) (mem_Icc.mp (hf i hi)).2

theorem Room.weight (h : o.Room X m δ) (c : Config I U V o X m j δ)
    {M : ℝ} (hn : 0 ≤ M) {a : α → ℝ} (ha : ∀ i ∈ I, |a i| ≤ M) :
    |(∑ i ∈ I, a i * o.screened X m (U i) (V i)) - normalVolume X m *
      ∑ i ∈ I, a i * (1/Short.val (U i ∪ V i))| ≤ M * (modelCost δ j X * (X/m)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.model c) hn)
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [mul_left_comm (normalVolume X m),← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (ha _ hi) (abs_nonneg _)

#print axioms ordinary_model
#print axioms Room.weight
end EHReflect.Arithmetic.Mode
