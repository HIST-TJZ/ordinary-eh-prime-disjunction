import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact divisor differences for a list of real log-parts. -/
noncomputable section
namespace EHReflect

def diff : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | a :: l, f, x => diff l f x - diff l f (x+a)

def Q (f : ℝ → ℝ) (l : List ℝ) : ℝ := diff l f 0

@[simp] theorem diff_nil (f : ℝ → ℝ) (x : ℝ) : diff [] f x = f x := rfl
theorem diff_cons (a : ℝ) (l : List ℝ) (f : ℝ → ℝ) (x : ℝ) :
    diff (a::l) f x = diff l f x - diff l f (x+a) := rfl

theorem diff_perm {l m : List ℝ} (p : l.Perm m) (f : ℝ → ℝ) (x : ℝ) :
    diff l f x = diff m f x := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih => simp only [diff_cons, ih]
  | swap a b l =>
    simp only [diff_cons]
    rw [show x+b+a=x+a+b by ring]
    ring
  | trans _ _ i j => exact (i _).trans (j _)

theorem Q_perm {l m : List ℝ} (p : l.Perm m) (f : ℝ → ℝ) :
    Q f l = Q f m := diff_perm p f 0

theorem diff_add (l : List ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    diff l (fun v => f v + g v) x = diff l f x + diff l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [diff_cons, ih]; ring

theorem diff_sub (l : List ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    diff l (fun v => f v - g v) x = diff l f x - diff l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [diff_cons, ih]; ring

theorem diff_mul (l : List ℝ) (f : ℝ → ℝ) (x c : ℝ) :
    diff l (fun v => c * f v) x = c * diff l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [diff_cons, ih]; ring

theorem diff_shift (l : List ℝ) (f : ℝ → ℝ) (x u : ℝ) :
    diff l (fun v => f (v+u)) x = diff l f (x+u) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [diff_cons, ih]
    rw [show x+a+u=x+u+a by ring]

theorem Q_cons_diff (f : ℝ → ℝ) (a : ℝ) (l : List ℝ) :
    Q f (a::l) = Q (fun v => f v - f (v+a)) l := by
  simp only [Q, diff_cons, diff_sub, diff_shift]

theorem diff_reflect (l : List ℝ) (f : ℝ → ℝ) (S x : ℝ) :
    diff l (fun v => f (S-v)) x =
      (-1:ℝ)^l.length * diff l f (S-x-l.sum) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    simp only [diff_cons, ih, List.length_cons, List.sum_cons, pow_succ]
    rw [show S-x-l.sum=(S-x-(a+l.sum))+a by ring,
      show S-(x+a)-l.sum=S-x-(a+l.sum) by ring]
    ring

theorem Q_reflect (l : List ℝ) (f : ℝ → ℝ) :
    Q (fun v => f (l.sum-v)) l = (-1:ℝ)^l.length * Q f l := by
  simp only [Q, diff_reflect, sub_zero, sub_self]

theorem Q_eliminate (l : List ℝ) (a : ℝ) (f : ℝ → ℝ) (S : ℝ)
    (h : S = a+l.sum) :
    Q f (a::l) = Q f l - (-1:ℝ)^l.length * Q (fun v => f (S-v)) l := by
  have h1 := diff_reflect l (fun v => f (S-v)) l.sum 0
  have h2 : (fun v => f (S-(l.sum-v))) = fun v => f (v+a) := by
    funext v
    rw [h, show a+l.sum-(l.sum-v)=v+a by ring]
  rw [h2, diff_shift, sub_zero, sub_self] at h1
  simp only [Q, diff_cons]
  rw [h1]

theorem diff_affine3 (l : List ℝ) (a b s x : ℝ) :
    diff (a::b::l) (fun v => s-v) x = 0 := by
  induction l generalizing a b x with
  | nil => simp only [diff_cons, diff_nil]; ring
  | cons c l ih => rw [diff_cons, ih, ih, sub_self]

def half (v : ℝ) : ℝ := max (1/2-v) 0

theorem half_reflection (t : ℝ) : half t - half (1-t) = 1/2-t := by
  unfold half
  by_cases ht : t ≤ 1/2
  · rw [max_eq_left (by linarith : 0 ≤ 1/2-t),
      max_eq_right (by linarith : 1/2-(1-t) ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : 1/2-t ≤ 0),
      max_eq_left (by linarith : 0 ≤ 1/2-(1-t))]
    ring

theorem Q_half_odd (l : List ℝ) (h : l.sum = 1) (ho : Odd l.length) :
    Q half l = if l.length = 1 then (1:ℝ)/2 else 0 := by
  have hr := Q_reflect l half
  rw [h, ho.neg_one_pow] at hr
  have hd := diff_sub l half (fun v => half (1-v)) 0
  have hf : (fun v => half v - half (1-v)) = fun v : ℝ => 1/2-v :=
    funext half_reflection
  rw [hf] at hd
  unfold Q at hr ⊢
  rw [hr] at hd
  cases l with
  | nil => simp at ho
  | cons a l =>
    cases l with
    | nil =>
      simp only [diff_cons, diff_nil, List.length_cons, List.length_nil] at hd ⊢
      simp only [List.sum_cons, List.sum_nil, add_zero] at h
      rw [if_pos trivial]
      linarith
    | cons b l =>
      rw [diff_affine3] at hd
      rw [if_neg (by simp)]
      linarith

def complete (j : ℕ) (S v : ℝ) : ℝ := (S-v)^j

theorem quadratic_zero (l : List ℝ) (a b c S x : ℝ) :
    diff (a::b::c::l) (complete 2 S) x = 0 := by
  induction l generalizing a b c x with
  | nil => simp only [diff_cons, diff_nil, complete]; ring
  | cons d l ih => rw [diff_cons, ih, ih, sub_self]

theorem cubic_zero (l : List ℝ) (a b c d S x : ℝ) :
    diff (a::b::c::d::l) (complete 3 S) x = 0 := by
  induction l generalizing a b c d x with
  | nil => simp only [diff_cons, diff_nil, complete]; ring
  | cons e l ih => rw [diff_cons, ih, ih, sub_self]

theorem Q_quadratic (l : List ℝ) :
    Q (complete 2 l.sum) l =
      match l with
      | [] => 0
      | [a] => a^2
      | [a,b] => 2*a*b
      | _ => 0 := by
  match l with
  | [] => simp [Q, complete]
  | [a] => simp [Q, diff_cons, complete]
  | [a,b] => simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil]; ring
  | a::b::c::l => exact quadratic_zero l a b c _ 0

theorem Q_cubic (l : List ℝ) :
    Q (complete 3 l.sum) l =
      match l with
      | [] => 0
      | [a] => a^3
      | [a,b] => 3*(a+b)*a*b
      | [a,b,c] => 6*a*b*c
      | _ => 0 := by
  match l with
  | [] => simp [Q, complete]
  | [a] => simp [Q, diff_cons, complete]
  | [a,b] => simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil]; ring
  | [a,b,c] => simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil]; ring
  | a::b::c::d::l => exact cubic_zero l a b c d _ 0

def shortPart (j : ℕ) (S h : ℝ) (χ : ℝ → ℝ) (v : ℝ) : ℝ :=
  (S-v)^j * (1-χ ((S-v)/h))

theorem completion_exact (l : List ℝ) (j : ℕ) (h : ℝ) (hh : h ≠ 0) (χ : ℝ → ℝ) :
    Q (complete j l.sum) l - Q (shortPart j l.sum h χ) l =
      (-1:ℝ)^l.length * (h^j * Q (fun v => (v/h)^j * χ (v/h)) l) := by
  let g := fun v : ℝ => (v/h)^j * χ (v/h)
  have he : (fun v => complete j l.sum v - shortPart j l.sum h χ v) =
      (fun v => h^j * g (l.sum-v)) := by
    funext v
    dsimp [complete, shortPart,g]
    rw [div_pow]
    rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j hh)]
    ring
  have hd := diff_sub l (complete j l.sum) (shortPart j l.sum h χ) 0
  rw [he, diff_mul, diff_reflect, sub_zero, sub_self] at hd
  unfold Q
  rw [← hd]
  dsimp [g]
  ring

#print axioms Q_half_odd
#print axioms completion_exact
#print axioms Q_quadratic
#print axioms Q_cubic
end EHReflect
