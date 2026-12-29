import EHReflect.PowerMoment

/-! Transfer the change of polynomial centre to the actual row.
The loss on passage to the target depends only on the target value. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments

variable {o : Mode} {b D h : ℝ} {X T k j : ℕ} {g : Parts → ℝ}

theorem Mode.Allowed.charge_clamp (ho : o.Allowed) {F G : Payoff} {a : ℝ}
    (hf : ∀ x T Z, PrefixRoom X k x T → ResidualInt X T → RealColumn X Z →
      Clamped a (F x T Z) (G x T Z)) :
    Clamped a (o.charge X k F) (o.charge X k G) := by
  refine ⟨ho.charge_mono (fun x T Z hx ht hz => (hf x T Z hx ht hz).1),?_⟩
  rw [← Mode.charge_mul]
  exact ho.charge_mono (fun x T Z hx ht hz => (hf x T Z hx ht hz).2)

theorem Clamped.distance {a u v : ℝ} (h : Clamped a u v) (ha : 0 ≤ a) (c : ℝ) :
    |u-c| ≤ |v-c| + a*|c| := by
  apply abs_le.mpr
  have hn := mul_nonneg ha (abs_nonneg c)
  have hl := le_abs_self (v-c)
  have hu := neg_le_abs (v-c)
  constructor
  · rcases le_total u c with h'|h'
    · have h₁ := mul_le_mul_of_nonneg_left (h'.trans (le_abs_self c)) ha
      linarith only [h.2,hu,h₁]
    · linarith only [h',hn,abs_nonneg (v-c)]
  · linarith only [h.1,hn,hl]

theorem PowerDomain.clamp (p : PowerDomain o b k D g) (hj : j = 2 ∨ j = 3)
    (hl : 0 < Real.log X) (hg : Real.log 3 / Real.log X ≤ cutoff b o.loss) :
    Clamped (drift (cutoff b o.loss) X) (o.moment (board X) b k j g)
      (o.charge X k (idealPower X j b g)) := by
  rw [moment_true]
  apply p.mode.charge_clamp
  intro x T Z hx ht _
  by_cases he : (g ∘ topUp) x = 0
  · change g (topUp x) = 0 at he
    simp only [Clamped,truePower,idealPower,he,zero_mul,mul_zero,le_refl,and_self]
  exact (compare_point hj hl p.span hg (p.high he) hx ht).scale (p.nn _)
    (show 0 ≤ shieldAt X b Z from shield_nn _ _ _)

#print axioms PowerDomain.clamp
#print axioms Clamped.distance
end EHReflect.Arithmetic
