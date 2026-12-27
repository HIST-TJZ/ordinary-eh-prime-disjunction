import EHReflect.OppPowers

/-! Compare ideal and actual weights with the same drift on the other column. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology MeasureTheory Moments
open scoped ContDiff

variable {o : Mode} {b D h : ℝ} {X T k j : ℕ} {g : Parts → ℝ}

theorem flip_moment_true (o : Mode) (X k j : ℕ) (b : ℝ) (g : Parts → ℝ) :
    o.flipMoment (board X) b k j g = o.flipCharge X k (truePower X j b g) := by
  rw [Mode.flipMoment,board_L,← Mode.flip_charge_right]
  simp only [truePower,mul_assoc]
  rfl

theorem Mode.Allowed.flip_charge_clamp (ho : o.Allowed) {F G : Payoff} {a : ℝ}
    (hf : ∀ x T Z, PrefixRoom X k x T → ResidualInt X T → RealColumn X Z →
      Clamped a (F x T Z) (G x T Z)) :
    Clamped a (o.flipCharge X k F) (o.flipCharge X k G) := by
  refine ⟨ho.flip_charge_mono (fun x T Z hx ht hz => (hf x T Z hx ht hz).1),?_⟩
  rw [← Mode.flip_charge_mul]
  exact ho.flip_charge_mono (fun x T Z hx ht hz => (hf x T Z hx ht hz).2)

theorem PowerDomain.flip_clamp (p : PowerDomain o b k D g) (hj : j = 2 ∨ j = 3)
    (hl : 0 < Real.log X) (hg : Real.log 3 / Real.log X ≤ cutoff b o.loss) :
    Clamped (drift (cutoff b o.loss) X) (o.flipMoment (board X) b k j g)
      (o.flipCharge X k (idealPower X j b g)) := by
  rw [flip_moment_true]
  apply p.mode.flip_charge_clamp
  intro x T Z hx ht _
  by_cases he : (g ∘ topUp) x = 0
  · change g (topUp x) = 0 at he
    simp only [Clamped,truePower,idealPower,he,zero_mul,mul_zero,le_refl,and_self]
  exact (compare_point hj hl p.span hg (p.high he) hx ht).scale (p.nn _)
    (show 0 ≤ shieldAt X b Z from shield_nn _ _ _)


#print axioms flip_moment_true
#print axioms Mode.Allowed.flip_charge_clamp
#print axioms PowerDomain.flip_clamp
end EHReflect.Arithmetic
