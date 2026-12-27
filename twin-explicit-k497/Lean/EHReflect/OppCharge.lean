import EHReflect.LocalConclusion

/-! Linearity and integration on the existing opposite-column prefix expansion. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology MeasureTheory Moments
open scoped ContDiff

theorem Mode.flip_charge_add (o : Mode) (X k : ℕ) (F G : Payoff) :
    o.flipCharge X k (fun x T Z => F x T Z + G x T Z) = o.flipCharge X k F + o.flipCharge X k G := by
  simp only [flipCharge,prefix_add,count_add]

theorem Mode.flip_charge_mul (o : Mode) (X k : ℕ) (c : ℝ) (F : Payoff) :
    o.flipCharge X k (fun x T Z => c * F x T Z) = c * o.flipCharge X k F := by
  simp only [flipCharge,count,prefixSum,mul_sum]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro l _
  ring

theorem Mode.flip_charge_sum {α : Type*} (o : Mode) (X k : ℕ) (s : Finset α) (F : α → Payoff) :
    o.flipCharge X k (fun x T Z => ∑ i ∈ s, F i x T Z) = ∑ i ∈ s, o.flipCharge X k (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [flipCharge,count,prefixSum]
  | @insert i s hi ih => simp only [sum_insert hi,flip_charge_add,ih]

theorem Mode.flip_charge_integral (o : Mode) (X k : ℕ) {F : ℝ → Payoff}
    (hc : ∀ x T Z, Continuous fun u => F u x T Z) :
    Integrates (fun u => o.flipCharge X k (F u))
      (o.flipCharge X k (fun x T Z => ∫ u in (0:ℝ)..1, F u x T Z)) := by
  unfold flipCharge count prefixSum
  apply Integrates.scale
  apply Integrates.sum
  intro n _
  apply Integrates.scale
  apply Integrates.sum
  intro m _
  apply Integrates.sum
  intro l _
  exact Integrates.scale _ ⟨hc _ _ _,rfl⟩


#print axioms Mode.flip_charge_add
#print axioms Mode.flip_charge_mul
#print axioms Mode.flip_charge_sum
#print axioms Mode.flip_charge_integral
end EHReflect.Arithmetic
