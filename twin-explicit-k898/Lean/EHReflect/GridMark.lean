import EHReflect.GridCount

/-! The sum of all coordinate marks equals the rank times the first mark. Only the first transposition is needed in the induction. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments

def Symm (f : Word → ℝ) : Prop := ∀ u v : Word, u.Perm v → f u = f v

def head (w : Word) : ℝ := w.getD 0 0

theorem flip_head {n D : ℕ} {f : Word → ℝ} (hf : Symm f) :
    (∑ w ∈ counts (n+2) D, head w.tail * f w) =
      ∑ w ∈ counts (n+2) D, head w * f w := by
  refine Eq.trans ?_ (flip_sum (n+2) D (fun w => head w * f w))
  apply sum_congr rfl
  intro w hw
  rw [hf _ _ (flip_perm w)]
  have hl := (mem.mp hw).1
  rcases w with (_|⟨x,(_|⟨y,w⟩)⟩)
  · simp at hl
  · simp at hl
  · rfl

theorem mark (n D : ℕ) {f : Word → ℝ} (hf : Symm f) :
    (D:ℝ) * (∑ w ∈ counts n D, f w) =
      n * (∑ w ∈ counts n D, head w * f w) := by
  induction n generalizing f D with
  | zero => by_cases h : D = 0 <;> simp [counts,h]
  | succ n ih =>
    have h₁ : (D:ℝ) * (∑ w ∈ counts (n+1) D, f w) =
        (∑ w ∈ counts (n+1) D, head w*f w) +
        n*(∑ w ∈ counts (n+1) D, head w.tail*f w) := by
      rw [sum_counts,sum_counts,sum_counts,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl ?_
      intro x hx
      have hs : Symm (fun w => f (x::w)) := fun u v hu => hf _ _ (hu.cons x)
      have ht := ih (D-x) hs
      have hx' : x ≤ D := Nat.le_of_lt_succ (mem_range.mp hx)
      rw [Nat.cast_sub hx'] at ht
      simp only [List.tail_cons,show ∀ w : Word, head (x::w) = x from fun _ => rfl,← mul_sum]
      linarith only [ht]
    rw [h₁,Nat.cast_succ,add_mul,one_mul,add_comm]
    cases n with
    | zero => simp
    | succ n => rw [flip_head hf]

#print axioms flip_head
#print axioms mark
end EHReflect.Grid
