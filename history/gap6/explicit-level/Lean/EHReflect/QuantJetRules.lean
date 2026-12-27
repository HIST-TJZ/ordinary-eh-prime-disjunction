import EHReflect.QuantJet

/-! Explicit product, affine composition, power, and reciprocal rules. -/
noncomputable section
namespace EHReflect.Resolution
open Set

def productPrice (n : ℕ) (B C : ℝ) := 2^n*B*C

def powerPrice (n : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => productPrice n (powerPrice n B k) B

def inversePrice (B H : ℝ) : ℕ → ℝ
  | 0 => H
  | k+1 => H + productPrice k B (productPrice k (inversePrice B H k) (inversePrice B H k))

namespace Jet
variable {S T : Set ℝ} {n : ℕ} {B C A H : ℝ} {F G : ℝ → ℝ}

theorem mul (h : Jet S n B F) (g : Jet S n C G) :
    Jet S n (productPrice n B C) (fun x => F x*G x) := by
  have hb := h.nn
  have hc := g.nn
  have hh (i : ℕ) (x y : ℝ) (h₁ : |x| ≤ B) (h₂ : |y| ≤ C) :
      |x*y| ≤ productPrice i B C := by
    rw [abs_mul,productPrice]
    exact mul_le_mul (h₁.trans (le_mul_of_one_le_left hb
      (one_le_pow₀ (by norm_num)))) h₂ (abs_nonneg _) (by positivity)
  induction n generalizing F G with
  | zero =>
    exact ⟨by unfold productPrice; positivity,fun x hx => hh _ _ _ (h.bound x hx) (g.bound x hx),
      h.cont.mul g.cont⟩
  | succ n ih =>
    refine ⟨by unfold productPrice; positivity,fun x hx => hh _ _ _ (h.bound x hx) (g.bound x hx),
      fun x => deriv F x * G x + F x * deriv G x,
      fun x => (h.next.1 x).mul (g.next.1 x),?_⟩
    have hi := (ih h.next.2 g.lower).add (ih h.lower g.next.2)
    exact hi.mono (subset_refl _) (by unfold productPrice; rw [pow_succ]; exact le_of_eq (by ring))

theorem pow (h : Jet S n B F) (k : ℕ) :
    Jet S n (powerPrice n B k) (fun x => F x ^ k) := by
  induction k with
  | zero => simp only [pow_zero,powerPrice]; exact const _ _ (by norm_num)
  | succ k ih =>
    simp only [pow_succ,powerPrice]
    exact ih.mul h

theorem affine_comp (h : Jet T n B F) (hA : 1 ≤ A) {a b : ℝ} (ha : |a| ≤ A)
    (hS : ∀ x ∈ S, a*x+b ∈ T) :
    Jet S n (B*A^n) (fun x => F (a*x+b)) := by
  have hb := h.nn
  have hp := zero_le_one.trans hA
  induction n generalizing F with
  | zero =>
    rw [pow_zero,mul_one]
    exact ⟨hb,fun x hx => h.bound _ (hS x hx),h.cont.comp (by fun_prop)⟩
  | succ n ih =>
    refine ⟨by positivity,fun x hx => (h.bound _ (hS x hx)).trans
      (le_mul_of_one_le_right hb (one_le_pow₀ hA)),fun x => deriv F (a*x+b)*a,?_,?_⟩
    · intro x
      have he : HasDerivAt (fun y => a*y+b) a x := by
        simpa using (((hasDerivAt_id' x).const_mul a).add_const b)
      exact (h.next.1 _).comp x he
    · apply ((ih h.next.2).scale a).mono (subset_refl _)
      rw [pow_succ,← mul_assoc]
      exact mul_le_mul_of_nonneg_left ha (by positivity)

theorem affine_global (h : Jet Set.univ n B F) (hA : 1 ≤ A)
    {a : ℝ} (ha : |a| ≤ A) (b : ℝ) (S : Set ℝ) :
    Jet S n (B*A^n) (fun x => F (a*x+b)) :=
  h.affine_comp hA ha (fun _ _ => mem_univ _)

theorem neg (h : Jet S n B F) : Jet S n B (fun x => -F x) := by
  simpa using h.scale (-1)

theorem inverse (h : Jet S n B F) (hH : 0 ≤ H)
    (hd : ∀ x, F x ≠ 0) (hI : ∀ x ∈ S, |(F x)⁻¹| ≤ H) :
    Jet S n (inversePrice B H n) (fun x => (F x)⁻¹) := by
  induction n with
  | zero => exact ⟨hH,hI,h.cont.inv₀ hd⟩
  | succ n ih =>
    have hf := ih h.lower
    have hg := h.next.2.neg.mul (hf.mul hf)
    rw [inversePrice]
    refine ⟨add_nonneg hH hg.nn,fun x hx => (hI x hx).trans (le_add_of_nonneg_right hg.nn),
      fun x => -deriv F x*((F x)⁻¹*(F x)⁻¹),?_,hg.mono (subset_refl _) (le_add_of_nonneg_left hH)⟩
    intro x
    have hh := (h.next.1 x).inv (hd x)
    convert hh using 1
    rw [div_eq_mul_inv,← inv_pow,sq]

#print axioms inverse
#print axioms affine_global
end Jet
end EHReflect.Resolution
