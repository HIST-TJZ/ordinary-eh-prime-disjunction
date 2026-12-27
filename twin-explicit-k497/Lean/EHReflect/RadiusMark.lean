import EHReflect.MarginConclusion

/-! Mark a coordinate by the reciprocal of its positive count. Empty counts contribute zero. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset
open scoped ContDiff

open Moments Grid

def reciprocal : Word → ℝ
  | [] => 0
  | i::w => 1/(i:ℝ) + reciprocal w

theorem reciprocal_nn (w : Word) : 0 ≤ reciprocal w := by
  induction w with
  | nil => exact le_rfl
  | cons x w ih => rw [reciprocal];positivity

theorem flip_mark {n D : ℕ} {f : Word → ℝ} (hf : Symm f) :
    (∑ w ∈ counts (n+2) D, (1/head w.tail) * f w) =
      ∑ w ∈ counts (n+2) D, (1/head w) * f w := by
  refine Eq.trans ?_ (flip_sum (n+2) D (fun w => (1/head w) * f w))
  apply sum_congr rfl
  intro w hw
  rw [hf _ _ (flip_perm w)]
  have hl := (Grid.mem.mp hw).1
  rcases w with (_|⟨x,(_|⟨y,w⟩)⟩)
  · simp at hl
  · simp at hl
  · rfl

theorem mark_all (n D : ℕ) {f : Word → ℝ} (hf : Symm f) :
    (∑ w ∈ counts n D, reciprocal w * f w) =
      n * (∑ w ∈ counts n D, (1/head w) * f w) := by
  induction n generalizing f D with
  | zero => by_cases h : D = 0 <;> simp [counts,h,reciprocal]
  | succ n ih =>
    have h₁ : (∑ w ∈ counts (n+1) D, reciprocal w * f w) =
        (∑ w ∈ counts (n+1) D, (1/head w)*f w) +
        n*(∑ w ∈ counts (n+1) D, (1/head w.tail)*f w) := by
      rw [sum_counts,sum_counts,sum_counts,mul_sum,← sum_add_distrib]
      refine sum_congr rfl ?_
      intro x _
      have hs : Symm (fun w => f (x::w)) := fun u v hu => hf _ _ (hu.cons x)
      have ht := ih (D-x) hs
      simp only [reciprocal,List.tail_cons,show ∀ w : Word, head (x::w) = x from fun _ => rfl,
        add_mul,sum_add_distrib]
      rw [ht]
    rw [h₁,Nat.cast_succ,add_mul,one_mul,add_comm]
    cases n with
    | zero => simp
    | succ n => rw [flip_mark hf]

def markedMass (n D : ℕ) (F : ℕ → ℝ) :=
  (∑ w ∈ counts n D, reciprocal w * Grid.sq F w)/(n.factorial:ℝ)

theorem mark_nn (n D : ℕ) (F : ℕ → ℝ) : 0 ≤ markedMass n D F :=
  div_nonneg (sum_nonneg fun w _ => mul_nonneg (reciprocal_nn w)
    (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

theorem mark_drop (i : ℕ) (F : ℕ → ℝ) (w : Word) :
    (1/head (i::w)) * Grid.sq F (i::w) = (1/(i:ℝ)^2) * Grid.sq (step F i) w := by
  rw [← mark_cons,show head (i::w) = i from rfl]
  by_cases hi : i=0
  · simp [hi]
  field_simp
  ring

theorem mark_step (n D : ℕ) (F : ℕ → ℝ) :
    markedMass (n+1) D F =
      ∑ i ∈ range (D+1), (1/(i:ℝ)^2) * mass n (D-i) (step F i) := by
  rw [markedMass,mark_all _ _ (sq_symm F),sum_counts]
  simp_rw [mark_drop,mass,← mul_sum,← mul_div_assoc]
  rw [← sum_div,Nat.factorial_succ,Nat.cast_mul]
  exact mul_div_mul_left _ _ (by positivity)

#print axioms reciprocal_nn
#print axioms flip_mark
#print axioms mark_all
#print axioms mark_nn
#print axioms mark_drop
#print axioms mark_step

end EHReflect.Resolution.Radius
