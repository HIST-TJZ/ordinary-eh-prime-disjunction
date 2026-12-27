import EHReflect.Inflow

/-! The entire multiplier sum has logarithmic mass, sufficient for
all errors before evaluation of the main kernels. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

def Mode.ratio (o : Mode) (X : ℕ) :=
  ∑ m ∈ o.multipliers X, o.factorMark X m * (1/(m:ℝ))

variable {o : Mode} {X k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test}

theorem Stage.sum_inv (h : Stage o X δ) :
    ∑ m ∈ o.multipliers X, 1/(m:ℝ) ≤ logOne X :=
  reciprocal_le fun m hm => mem_Icc.mpr ⟨(h.room m hm).pos,(h.room m hm).toLocation.mark_le⟩

theorem Mode.Allowed.ratio_nn (h : o.Allowed) (X : ℕ) : 0 ≤ o.ratio X :=
  sum_nonneg fun _ hm => mul_nonneg (h.mark_bounds hm).1 (by positivity)

@[simp] theorem Mode.direct_ratio (s : Bool) (X : ℕ) : (Mode.direct s).ratio X = 1 := by
  simp [ratio,multipliers,factorMark]

def Test.reference (J : Test) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  normalVolume X 1 * J.main X k K * o.ratio X

theorem Test.ShortTest.mean (t : J.ShortTest o X k K δ M) (h : Stage o X δ) :
    |J.outgoing o X k K - J.reference o X k K| ≤
      3 * logOne X * M * (X * cost δ k X) := by
  have hc := cost_nn δ k X
  have hm := t.nn
  rw [outgoing,reference,Mode.ratio,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh := mul_le_mul_of_nonneg_left h.sum_inv
    (show 0 ≤ 3*M*(X*cost δ k X) by positivity)
  refine le_trans ?_ (hh.trans (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro m hi
  have he : normalVolume X 1 * J.main X k K * (o.factorMark X m * (1/(m:ℝ))) =
      o.factorMark X m * (normalVolume X m * J.main X k K) := by
    simp only [normalVolume,Nat.cast_one]
    ring
  have ha := h.allowed.mark_bounds hi
  rw [he,← mul_sub,abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_mul ha.2 (t.open_cost (h.room m hi)) (abs_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))

#print axioms Test.ShortTest.mean
end EHReflect.Arithmetic
