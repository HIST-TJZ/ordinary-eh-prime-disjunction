import EHReflect.GridDiff

/-! Even-rank finite differences are preserved by reflection averaging.
This algebra replaces the longer alternating-total proof. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Moments Grid

def reflectAverage (D : ℕ) (F : ℕ → ℝ) (j : ℕ) :=
  (F j + F (D-j))/2

theorem fd_local (w : Word) (F G : ℕ → ℝ)
    (h : ∀ i ≤ w.sum, F i = G i) : fd w F = fd w G := by
  induction w generalizing F G with
  | nil => exact h 0 (by simp)
  | cons a w ih =>
    rw [fd,fd]
    apply ih
    intro i hi
    unfold step
    rw [h i (by simp only [List.sum_cons]; omega),
      h (i+a) (by simp only [List.sum_cons]; omega)]

theorem fd_scale (w : Word) (a : ℝ) (F : ℕ → ℝ) :
    fd w (fun i => a * F i) = a * fd w F := by
  induction w generalizing F with
  | nil => rfl
  | cons b w ih =>
    rw [fd,fd]
    have he : step (fun i => a*F i) b = fun i => a*step F b i := by
      funext i
      unfold step
      ring
    rw [he,ih]

theorem fd_add' (w : Word) (F G : ℕ → ℝ) :
    fd w (fun i => F i + G i) = fd w F + fd w G := by
  induction w generalizing F G with
  | nil => rfl
  | cons b w ih =>
    rw [fd,fd,fd]
    have he : step (fun i => F i+G i) b =
      fun i => step F b i + step G b i := by
      funext i
      unfold step
      ring
    rw [he,ih]

theorem fd_reflection (w : Word) (F : ℕ → ℝ) :
    fd w (fun i => F (w.sum-i)) = (-1:ℝ)^w.length * fd w F := by
  induction w generalizing F with
  | nil => simp [fd]
  | cons a w ih =>
    rw [fd,fd,List.sum_cons,List.length_cons]
    have he : fd w (step (fun i => F (a+w.sum-i)) a) =
        fd w (fun i => (-1:ℝ)*step F a (w.sum-i)) := by
      apply fd_local
      intro i hi
      simp only [step]
      rw [show a+w.sum-i = w.sum-i+a by omega,
        show a+w.sum-(i+a) = w.sum-i by omega]
      ring
    rw [he,fd_scale,ih,pow_succ]
    ring

theorem fd_even_average (w : Word) (D : ℕ) (F : ℕ → ℝ)
    (hD : w.sum = D) (he : Even w.length) :
    fd w (reflectAverage D F) = fd w F := by
  have hs : (-1:ℝ)^w.length = 1 := by
    obtain ⟨k,hk⟩ := he
    rw [hk,← two_mul,pow_mul]
    norm_num
  have hf := fd_reflection w F
  rw [hD,hs,one_mul] at hf
  have hform : reflectAverage D F = fun i => (1/2:ℝ)*(F i+F (D-i)) := by
    funext i
    unfold reflectAverage
    ring
  rw [hform,fd_scale,fd_add',hf]
  ring


#print axioms fd_reflection
#print axioms fd_even_average
end EHReflect.Resolution.Radius
