import EHReflect.K91SpanAffine
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

def costA91 (α : ℕ → Bool → ℝ) (k : ℕ) (p : Bool) :=
    α k p + ∑ j ∈ range (k-1), |step91 k p (j+1)-α k p| * tau91 j (k-2-j)

def costC91 (α : ℕ → Bool → ℝ) (k : ℕ) (p : Bool) :=
    -α k p + ∑ j ∈ range (k-1), |step91 k p (j+1)-α k p| * sigma91 j (k-2-j)

theorem chainCostAffine91 (α : ℕ → Bool → ℝ) (k r : ℕ) (p : Bool) :
    chainCost91 (fun k p _ => α k p) k p r = costA91 α k p*(r:ℝ)+costC91 α k p := by
  simp only [chainCost91,costA91,costC91,spanAffine91,affinePrice91,mul_add,mul_sum,add_mul,sum_add_distrib]
  have he : (∑ j ∈ range (k-1), |step91 k p (j+1)-α k p| * (tau91 j (k-2-j)*(r:ℝ))) =
      (∑ j ∈ range (k-1), |step91 k p (j+1)-α k p| * tau91 j (k-2-j)) * r := by
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    ring
  rw [he]
  ring

structure AffineCert91 (α A C : ℕ → Bool → ℝ) (J : ℕ) : Prop where
  nonnegA : ∀ k≤J,∀ p,0≤A k p
  nonnegAC : ∀ k≤J,∀ p,0≤A k p+C k p
  stepA : ∀ k≤J,∀ p,costA91 α k p+∑ j ∈ range (k-1),
    step91 k p (j+1)*A (k-1-j) (!p) ≤ A k p
  stepC : ∀ k≤J,∀ p,costC91 α k p+∑ j ∈ range (k-1),
    step91 k p (j+1)*(A (k-1-j) (!p)+C (k-1-j) (!p)) ≤ C k p

theorem chainBoundAffine91 {α A C : ℕ → Bool → ℝ} {J : ℕ}
    (h : AffineCert91 α A C J) (n k r : ℕ) (p : Bool) (hk : k≤J) (hr : 1≤r) :
    chainFee91 (fun k p _=>α k p) n k p r≤ A k p*(r:ℝ)+C k p := by
  induction n generalizing k r p with
  | zero =>
    simp only [chainFee91]
    have H := h.nonnegAC k hk p
    have H' := mul_le_mul_of_nonneg_left (show (1:ℝ)≤r by exact_mod_cast hr) (h.nonnegA k hk p)
    linarith only [H,H']
  | succ n ih =>
    simp only [chainFee91,chainCostAffine91]
    have hF : (∑ j ∈ range (k-1), step91 k p (j+1) *
        chainFee91 (fun k p _=>α k p) n (k-1-j) (!p) (r+1)) ≤
      ∑ j ∈ range (k-1), step91 k p (j+1)*(A (k-1-j) (!p)*((r:ℝ)+1)+C (k-1-j) (!p)) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have H := ih (k-1-j) (r+1) (!p) (by omega) (by omega)
      push_cast at H
      exact mul_le_mul_of_nonneg_left H (step91_nn _ _ _)
    have hsplit : (∑ j ∈ range (k-1), step91 k p (j+1)*(A (k-1-j) (!p)*((r:ℝ)+1)+C (k-1-j) (!p))) =
        (∑ j ∈ range (k-1), step91 k p (j+1)*A (k-1-j) (!p)) * r +
         ∑ j ∈ range (k-1), step91 k p (j+1)*(A (k-1-j) (!p)+C (k-1-j) (!p)) := by
      rw [sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      ring
    rw [hsplit] at hF
    have HA := mul_le_mul_of_nonneg_right (h.stepA k hk p) (show 0≤(r:ℝ) by positivity)
    have HC := h.stepC k hk p
    linarith only [hF,HA,HC]

#print axioms chainBoundAffine91
end EHReflect.Moments.Coupled
