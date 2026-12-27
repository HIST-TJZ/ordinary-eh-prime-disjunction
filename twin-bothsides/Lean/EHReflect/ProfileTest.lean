import EHReflect.Variance
import EHReflect.Marking

/-! Measurability and finite-rank bounds of finite differences of bounded profiles. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set

structure ProfileTest (F : ℝ → ℝ) : Prop where
  meas : Measurable F
  bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, 0 ≤ x → |F x| ≤ B

theorem ProfileTest.step {F : ℝ → ℝ} (hF : ProfileTest F) {h : ℝ} (hh : 0 ≤ h) :
    ProfileTest (stepDiff F h) := by
  obtain ⟨B,hB,h⟩ := hF.bd
  refine ⟨hF.meas.sub (hF.meas.comp (measurable_id.add measurable_const)),B+B,by positivity,?_⟩
  intro t ht
  exact (abs_sub _ _).trans (add_le_add (h _ ht) (h _ (add_nonneg ht hh)))

theorem diff_box_bound {F : ℝ → ℝ} {B : ℝ} (h : ∀ x, 0 ≤ x → |F x| ≤ B)
    {l : Parts} (hl : inBox l) {x : ℝ} (hx : 0 ≤ x) :
    |diff l F x| ≤ 2^l.length * B := by
  induction l generalizing x with
  | nil => simpa using h x hx
  | cons t l ih =>
    have hm := List.forall_mem_cons.mp hl
    rw [diff_cons,List.length_cons,pow_succ']
    refine (abs_sub _ _).trans ?_
    have h₁ := ih hm.2 hx
    have h₂ := ih hm.2 (add_nonneg hx hm.1.1)
    linarith only [h₁,h₂]

theorem ProfileTest.Qtest {F : ℝ → ℝ} (hF : ProfileTest F) (k : ℕ) : STest k (Q F) := by
  obtain ⟨B,hB,h⟩ := hF.bd
  refine ⟨meas_Q hF.meas,2^k*B,by positivity,?_⟩
  intro l hl hb
  rw [← hl]
  exact diff_box_bound h hb le_rfl

theorem Q_symm (F : ℝ → ℝ) : SymmetricTest (Q F) := fun _ _ h => Q_perm h F

theorem Q_pow_symm (F : ℝ → ℝ) (k : ℕ) :
    SymmetricTest (fun l => Q F l ^ k) := fun _ _ h => congrArg (· ^ k) (Q_perm h F)

theorem Q_step (F : ℝ → ℝ) (x : ℝ) (l : Parts) :
    Q F (x::l) = Q (stepDiff F x) l := Q_cons_diff _ _ _

theorem Q_single (F : ℝ → ℝ) (x : ℝ) : Q F [x] = F 0 - F x := by
  simp [Q,diff_cons]

#print axioms ProfileTest.Qtest
end EHReflect
