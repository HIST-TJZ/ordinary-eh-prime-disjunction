import EHReflect.MomentBridge
import EHReflect.Marking
import Mathlib.Data.Nat.Choose.Basic

/-! Factorial-scaled monomials on actual simplices. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Finset

@[fun_prop] theorem tail_meas : Measurable (List.tail : Parts → Parts) := by
  apply parts_meas
  · simp only [List.length_tail]
    exact (length_meas.sub measurable_const)
  intro i
  have he : (fun l : Parts => l.tail.getD i 0) = (fun l : Parts => l.getD (i+1) 0) := by
    funext l
    cases l <;> simp
  rw [he]
  exact coord_meas _

theorem inBox.tail {l : Parts} (h : inBox l) : inBox l.tail :=
  fun x hx => h x (List.mem_of_mem_tail hx)

theorem STest.tail {f : Parts → ℝ} {k : ℕ} (h : STest k f) :
    STest (k+1) (fun l => f l.tail) := by
  obtain ⟨B,hB,hb⟩ := h.bd
  exact ⟨h.meas.comp tail_meas,B,hB,fun l hl ht => hb _ (by simp [hl]) ht.tail⟩

namespace Moments

def term (n : ℕ) (x : ℝ) := x^n / n.factorial

def mon : Word → Parts → ℝ
  | [],_ => 1
  | n::w,l => term n (l.getD 0 0) * mon w l.tail

@[simp] theorem mon_cons (n : ℕ) (w : Word) (x : ℝ) (l : Parts) :
    mon (n::w) (x::l) = term n x * mon w l := by simp [mon]

@[simp] theorem term_zero (x : ℝ) : term 0 x = 1 := by simp [term]
@[simp] theorem term_one (x : ℝ) : term 1 x = x := by simp [term]

theorem term_succ (n : ℕ) (x : ℝ) :
    x * term n x = ((n:ℝ)+1) * term (n+1) x := by
  unfold term
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  ring

theorem term_add (n : ℕ) (x y : ℝ) :
    term n (x+y) = ∑ i ∈ range (n+1), term i x * term (n-i) y := by
  unfold term
  rw [add_pow,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  have he : (n.choose i : ℝ)*i.factorial*(n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  field_simp
  linear_combination (x^i*y^(n-i)) * he

theorem mon_meas (w : Word) : Measurable (mon w) := by
  induction w with
  | nil => exact measurable_const
  | cons n w ih =>
    exact (((coord_meas 0).pow_const n).div_const _).mul (ih.comp tail_meas)

theorem mon_test (w : Word) : STest w.length (mon w) := by
  induction w with
  | nil => exact STest.const 0 1
  | cons n w ih =>
    exact ((((STest.coord (w.length+1) 0).pow n).mul
      (STest.const _ ((n.factorial:ℝ)⁻¹))).mul ih.tail)

theorem term_bounds (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : term n x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := hx
  unfold term
  exact ⟨by positivity,div_le_one_of_le₀ ((pow_le_one₀ hl hu).trans
    (by exact_mod_cast Nat.factorial_pos n : (1:ℝ) ≤ n.factorial)) (by positivity)⟩

theorem mon_bounds (w : Word) {l : Parts} (hl : inBox l) : mon w l ∈ Icc (0:ℝ) 1 := by
  induction w generalizing l with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons n w ih =>
    obtain ⟨h₁,h₂⟩ := term_bounds n (hl.coord 0)
    obtain ⟨h₃,h₄⟩ := ih hl.tail
    exact ⟨mul_nonneg h₁ h₃,mul_le_one₀ h₂ h₃ h₄⟩

theorem mon_zeros (n : ℕ) (l : Parts) : mon (zeros n) l = 1 := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [zeros,List.replicate_succ,mon,term_zero,one_mul]
    exact ih _

def weight (w : Word) : ℝ := (grade w - 1).factorial
def raw (f : Parts → ℝ) (w : Word) := ∫ l, mon w l * f l ∂simplex (w.length-1) 1
def integralMom (f : Parts → ℝ) (w : Word) := weight w * raw f w

def AllTests (f : Parts → ℝ) := ∀ k : ℕ, STest k f

theorem weight_pos (w : Word) : 0 < weight w := by unfold weight; positivity

theorem raw_int {f : Parts → ℝ} (hf : AllTests f) {w : Word}
    {n : ℕ} (h : w.length = n+1) {s : ℝ} (hs : s ≤ 1) :
    Integrable (fun l => mon w l * f l) (simplex n s) :=
  (show STest (n+1) (fun l => mon w l * f l) from
    ((show STest (n+1) (mon w) by rw [← h]; exact mon_test w).mul (hf _))).integrable hs

#print axioms term_add
end Moments
end EHReflect
