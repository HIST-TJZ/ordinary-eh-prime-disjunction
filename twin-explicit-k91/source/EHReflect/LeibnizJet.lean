import EHReflect.LeibnizDivide
import EHReflect.QuantJetRules

/-! From all finite jets to a derivative sequence, and back to a uniform jet of any fixed order. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology Set

variable {f : ℝ → ℝ} {n : ℕ} {B : ℝ}

theorem individual (h : Jet univ n B f) (x : ℝ) : |D n f x| ≤ B := by
  induction n generalizing f with
  | zero => exact h.bound x (mem_univ x)
  | succ n ih =>
    rw [← Dnext]
    exact ih h.next.2

theorem tower (h : ∀ n, ∃ B, Jet univ n B f) : HasTower f := by
  have ht {k : ℕ} {C : ℝ} {g : ℝ → ℝ} (hg : Jet univ (k+1) C g) (x : ℝ) :
      HasDerivAt (D k g) (D (k+1) g x) x := by
    induction k generalizing g with
    | zero => exact hg.next.1 x
    | succ k ih =>
      rw [← Dnext k,← Dnext (k+1)]
      exact ih hg.next.2
  intro n x
  obtain ⟨_,hh⟩ := h (n+1)
  exact ht hh x

theorem uniform (h : HasTower f) (hp : 0 ≤ B)
    (hb : ∀ i ≤ n, ∀ x, |D i f x| ≤ B) : Jet univ n B f := by
  have hr (i j : ℕ) (hi : i+j ≤ n) : Jet univ j B (D i f) := by
    induction j generalizing i with
    | zero => exact ⟨hp,fun x _ => hb i (by omega) x,continuousD h i⟩
    | succ j ih =>
      exact ⟨hp,fun x _ => hb i (by omega) x,_,h i,ih (i+1) (by omega)⟩
  exact hr 0 n (by omega)

#print axioms individual
#print axioms tower
#print axioms uniform

end EHReflect.Resolution.Leibniz
