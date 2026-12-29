import EHReflect.SingleTotal

/-! Interchange with a parameter integral at the finite board, before
any limit is taken. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology MeasureTheory

structure Integrates (f : ℝ → ℝ) (a : ℝ) : Prop where
  cont : Continuous f
  eq : (∫ t in (0:ℝ)..1, f t) = a

theorem Integrates.scale {f : ℝ → ℝ} {a : ℝ} (c : ℝ) (h : Integrates f a) :
    Integrates (fun t => c*f t) (c*a) :=
  ⟨continuous_const.mul h.cont,by rw [intervalIntegral.integral_const_mul,h.eq]⟩

theorem Integrates.sum {α : Type*} {s : Finset α} {F : α → ℝ → ℝ} {A : α → ℝ}
    (h : ∀ i ∈ s, Integrates (F i) (A i)) :
    Integrates (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, A i) := by
  refine ⟨continuous_finset_sum _ fun i hi => (h i hi).cont,?_⟩
  rw [intervalIntegral.integral_finset_sum
    (f:=F) (fun i hi => (h i hi).cont.intervalIntegrable _ _)]
  exact sum_congr rfl fun i hi => (h i hi).eq

theorem Mode.charge_integral (o : Mode) (X k : ℕ) {F : ℝ → Payoff}
    (hc : ∀ x T Z, Continuous fun u => F u x T Z) :
    Integrates (fun u => o.charge X k (F u))
      (o.charge X k (fun x T Z => ∫ u in (0:ℝ)..1, F u x T Z)) := by
  unfold charge count prefixSum
  apply Integrates.scale
  apply Integrates.sum
  intro n _
  apply Integrates.scale
  apply Integrates.sum
  intro m _
  apply Integrates.sum
  intro l _
  exact Integrates.scale _ ⟨hc _ _ _,rfl⟩

theorem Integrates.bound {f : ℝ → ℝ} {a B : ℝ} (h : Integrates f a)
    (hh : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → f u ≤ B) : a ≤ B := by
  rw [← h.eq]
  have hi := intervalIntegral.integral_mono_on (μ:=volume) (f:=f) (g:=fun _ => B) zero_le_one
    (h.cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (fun u hu => hh u hu.1 hu.2)
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using hi

#print axioms Mode.charge_integral
end EHReflect.Arithmetic
