import EHReflect.GridMark

/-! Finite differences on the count lattice and their exact rank recurrence. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments

def step (F : ℕ → ℝ) (i x : ℕ) := F x - F (x+i)

def fd : Word → (ℕ → ℝ) → ℝ
  | [], F => F 0
  | i::w, F => fd w (step F i)

theorem steps (F : ℕ → ℝ) (a b : ℕ) :
    step (step F a) b = step (step F b) a := by
  funext x
  simp only [step,add_assoc,add_comm a b]
  ring

theorem fd_perm {u v : Word} (h : u.Perm v) (F : ℕ → ℝ) : fd u F = fd v F := by
  induction h generalizing F with
  | nil => rfl
  | cons x h ih => exact ih _
  | swap x y w => simp only [fd,steps F y x]
  | trans h₁ h₂ i₁ i₂ => exact (i₁ _).trans (i₂ _)

theorem fd_sub (w : Word) (F G : ℕ → ℝ) :
    fd w (fun i => F i-G i) = fd w F - fd w G := by
  induction w generalizing F G with
  | nil => rfl
  | cons a w ih =>
    have he : step (fun i => F i-G i) a = fun i => step F a i - step G a i := by
      funext i
      unfold step
      ring
    rw [fd,he,ih,fd,fd]

theorem fd_zero (w : Word) : fd w (fun _ => 0) = 0 := by
  simpa only [sub_self] using fd_sub w (fun _ => 0) (fun _ => 0)

theorem fd_null (w : Word) (F : ℕ → ℝ) (h : 0 ∈ w) : fd w F = 0 := by
  induction w generalizing F with
  | nil => simp at h
  | cons a w ih =>
    rw [fd]
    rcases List.mem_cons.mp h with ha|hh
    · subst a
      have hz : step F 0 = fun _ => 0 := by ext;simp [step]
      rw [hz,fd_zero]
    · exact ih _ hh

def sq (F : ℕ → ℝ) (w : Word) := (fd w F)^2/(w.prod:ℝ)

theorem sq_symm (F : ℕ → ℝ) : Symm (sq F) := by
  intro u v h
  rw [sq,sq,fd_perm h,h.prod_eq]

theorem mark_cons (F : ℕ → ℝ) (x : ℕ) (w : Word) :
    head (x::w) * sq F (x::w) = sq (step F x) w := by
  simp only [head,List.getD_cons_zero,sq,fd,List.prod_cons,Nat.cast_mul]
  cases x with
  | zero =>
    have hz : step F 0 = fun _ => 0 := by ext;simp [step]
    simp [hz,fd_zero]
  | succ x =>
    rw [← div_div,← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]

#print axioms steps
#print axioms fd_perm
#print axioms fd_sub
#print axioms fd_zero
#print axioms fd_null
#print axioms sq_symm
#print axioms mark_cons
end EHReflect.Grid
