import EHReflect.GridJet

/-! A sum of four sampled residuals represents one polynomial. Its discrete energy uses only the original first derivative bound. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Set

def coeffs (d : ℕ) : ℕ → (ℝ → ℝ) → ℕ → ℝ
  | 0,_ => fun _ => 0
  | n+1,f => fun i => sample d f i + coeffs d n (miss d f) i

def Slope (f : ℝ → ℝ) (B : ℝ) : Prop :=
  (∀ t, HasDerivAt f (deriv f t) t) ∧ (∀ t ∈ Icc (0:ℝ) 1, |deriv f t| ≤ B)

variable {d : ℕ} {B : ℝ} {f : ℝ → ℝ}

theorem coeffs_eval (d : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    f x-curve d (coeffs d 4 f) x = defect4 d f x := by
  simp only [coeffs,curve_add,curve_const,defect4,miss,smooth]
  ring

theorem slope_miss (hd : 0 < d) (h : Slope f B) : Slope (miss d f) (2*B) := by
  cases d with
  | zero => omega
  | succ d =>
    have h₁ (x : ℝ) := (h.1 x).sub (curve_deriv d (sample (d+1) f) x)
    have h₂ (x : ℝ) : deriv (miss (d+1) f) x =
        deriv f x - curve d (changeBy (d+1) (sample (d+1) f)) x := (h₁ x).deriv
    constructor
    · intro x
      rw [h₂]
      exact h₁ x
    · intro x hx
      rw [h₂,two_mul]
      exact (abs_sub _ _).trans (add_le_add (h.2 x hx) (curve_abs hx
        (fun i hi => sampled_diff hd h.1 h.2 i (Nat.lt_succ_of_le hi))))

theorem coeffs_lip (hd : 0 < d) (h : Slope f B) (n i : ℕ) (hi : i < d) :
    |changeBy d (coeffs d n f) i| ≤ ((2:ℝ)^n-1)*B := by
  induction n generalizing f B with
  | zero => simp [coeffs,changeBy]
  | succ n ih =>
    have he : changeBy d (coeffs d (n+1) f) i =
        changeBy d (sample d f) i + changeBy d (coeffs d n (miss d f)) i := by
      simp only [changeBy,coeffs]
      ring
    rw [he]
    refine ((abs_add_le _ _).trans (add_le_add (sampled_diff hd h.1 h.2 i hi)
      (ih (slope_miss hd h)))).trans_eq ?_
    rw [pow_succ]
    ring

theorem coeffs_energy (hd : 0 < d) (h : Slope f 8) :
    d*sqEnergy d (coeffs d 4 f) ≤ 16384 := by
  let F := coeffs d 4 f
  have ht (i : ℕ) (hi : i ∈ range d) : (d:ℝ)^2*(step F 1 i)^2 ≤ 16384 := by
    have hu : |changeBy d F i| ≤ 128 :=
      (coeffs_lip hd h 4 i (mem_range.mp hi)).trans (by norm_num)
    have he := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,changeBy,mul_pow,sub_sq_comm (F (i+1))] at he
    exact he.trans_eq (by norm_num)
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  rw [← mul_assoc,← pow_two,sqEnergy,mul_sum]
  exact (sum_le_sum ht).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

#print axioms coeffs_eval
#print axioms slope_miss
#print axioms coeffs_lip
#print axioms coeffs_energy
end EHReflect.Grid
