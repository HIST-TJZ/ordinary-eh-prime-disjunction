import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The homogeneous coefficient ratio used in the common-head Fourier
estimate. Inputs here are nonnegative frequencies bounded by U. No analytic
multipliers or prime density limits are assumed as global axioms. -/
noncomputable section
namespace Adjacent

def hom : List ℝ → ℕ → ℝ
  | [],0 => 1
  | [],_+1 => 0
  | _::_,0 => 1
  | x::l,n+1 => x * hom (x::l) n + hom l (n+1)
termination_by l n => (n, l.length)

theorem zero (l : List ℝ) : hom l 0 = 1 := by
  cases l <;> rw [hom]

theorem positive (l : List ℝ) (n : ℕ) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ hom l n := by
  induction n generalizing l with
  | zero => rw [zero];norm_num
  | succ n hn =>
    induction l with
    | nil => rw [hom]
    | cons a l ih =>
      rw [hom]
      exact add_nonneg (mul_nonneg (h a (by simp)) (hn _ h)) (ih (fun x hx => h x (by simp [hx])))

theorem first (l : List ℝ) (U : ℝ) (h : ∀ x ∈ l, x ≤ U) :
    hom l 1 ≤ l.length * U := by
  induction l with
  | nil => rw [hom];simp
  | cons a l ih =>
    have r := ih (fun x hx => h x (by simp [hx]))
    rw [hom,zero,List.length_cons,Nat.cast_succ]
    linarith only [r,h a (by simp)]

/-- Complete homogeneous functions satisfy a coefficientwise sharp ratio
at the constant vector U, including the empty list. -/
theorem ratio (U : ℝ) (l : List ℝ) (n : ℕ)
    (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ U) :
    ((n:ℝ)+1) * hom l (n+1) ≤ (l.length+(n:ℝ))*U*hom l n := by
  induction n generalizing l with
  | zero =>
    simpa only [zero,Nat.cast_zero,zero_add,one_mul,add_zero,mul_one] using
      first l U (fun x hx => (h x hx).2)
  | succ n hn =>
    induction l with
    | nil => rw [hom,hom];simp
    | cons a l ih =>
      have e := h a (by simp)
      have p := positive (a::l) (n+1) (fun u hu => (h u hu).1)
      have r := mul_nonneg (sub_nonneg.mpr e.2) p
      have q := mul_le_mul_of_nonneg_left (hn (a::l) h) e.1
      have w := ih (fun x hx => h x (by simp [hx]))
      rw [hom]
      have z : hom l (n+1) = hom (a::l) (n+1) - a * hom (a::l) n := by
        rw [hom]
        ring
      rw [z] at w
      simp only [Nat.cast_succ,List.length_cons] at q w ⊢
      linarith only [r,q,w]

/-- If tau*(j+1)*U ≤ 1 then the price of the next activation can be
subtracted from this one at every shared ordered frequency tuple. -/
theorem subtract (U τ : ℝ) (l : List ℝ) (n : ℕ)
    (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ U) (ht : 0 ≤ τ)
    (hc : τ * ((l.length:ℝ)+n+1) * U ≤ 1) :
    |(l.length+(n:ℝ)) * hom l n -
          τ * ((l.length:ℝ)+n+1) * hom l (n+1)| =
      (l.length+(n:ℝ)) * hom l n -
          τ * ((l.length:ℝ)+n+1) * hom l (n+1) := by
  let j := (l.length:ℝ) + n
  have hj : 0 ≤ j := by unfold j; positivity
  have p := positive l n (fun y hy => (h y hy).1)
  have q := positive l (n+1) (fun y hy => (h y hy).1)
  have b : hom l (n+1) ≤ j*U*hom l n := by
    have w := ratio U l n h
    unfold j
    linarith only [w,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) q]
  apply abs_of_nonneg
  apply sub_nonneg.mpr
  calc
    _ ≤ τ * (j+1) * (j*U*hom l n) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = (τ*(j+1)*U) * (j*hom l n) := by ring
    _ ≤ 1 * (j*hom l n) := mul_le_mul_of_nonneg_right hc (mul_nonneg hj p)
    _ = _ := by rw [one_mul]

theorem common (l : List ℝ) (n : ℕ) (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1/9)
    (d : l.length+n=5) :
    |5 * hom l n - 9 * hom l (n+1)| = 5 * hom l n - 9 * hom l (n+1) := by
  have g : (l.length:ℝ) + n = 5 := by exact_mod_cast d
  have w := subtract (1/9) (3/2) l n h (by norm_num) (by rw [g];norm_num)
  rw [g] at w
  norm_num at w
  exact abs_of_nonneg (sub_nonneg.mpr w)
end Adjacent
#print axioms Adjacent.ratio
#print axioms Adjacent.subtract
#print axioms Adjacent.common
