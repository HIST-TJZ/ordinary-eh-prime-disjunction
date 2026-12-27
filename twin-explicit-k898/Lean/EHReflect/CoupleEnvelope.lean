import EHReflect.CoupleLog

/-! Defect envelopes and child prices for a single prescribed cut. -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

variable {A B : ℝ} {N : ℕ} {F : Word → ℝ}

def Bounded (F : Word → ℝ) (N : ℕ) (A B : ℝ) : Prop :=
  ∀ l r p, grade (node l r p) ≤ N → |jump F l r p| ≤ A+B*(node l r p).length

theorem three (h : Bounded F N A B) (hB : 0 ≤ B)
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1)) ≤ N) :
    |jump F l (b::r) a + jump F (l++[a]) r b - jump F l r (a+b+1)| ≤
       price A B (node l r (a+b+1)).length (a+b+1) := by
  have he : node (l++[a]) r b = pair l r a b := by simp [node,pair]
  have h₁ := h l (b::r) a (by change grade (pair l r a b) ≤ N; rw [pair_grade]; exact hg)
  have h₂ := h (l++[a]) r b (by rw [he,pair_grade]; exact hg)
  have h₃ := h l r (a+b+1) hg
  rw [show node l (b::r) a = pair l r a b by rfl,pair_len,Nat.cast_succ] at h₁
  rw [he,pair_len,Nat.cast_succ] at h₂
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  refine le_trans ?_ (price_floor hB _ _ (Nat.succ_pos _))
  linarith only [h₁,h₂,h₃,hB]

theorem children (a b : ℕ) (P : ℝ) (hB : 0 ≤ B) (u v : ℕ → ℝ)
    (hu : ∀ j ∈ range a, |u j| ≤ P+3*B - (12*B/((a:ℝ)+b+1))*((j:ℝ)+1))
    (hv : ∀ j ∈ range b, |v j| ≤ P+3*B - (12*B/((a:ℝ)+b+1))*((b:ℝ)-j)) :
    |∑ j ∈ range a, u j| + |∑ j ∈ range b, v j| ≤ ((a:ℝ)+b)*P := by
  have h₁ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hu)
  have h₂ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hv)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_up] at h₁
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_down] at h₂
  linarith only [h₁,h₂,sum_gap hB a b]

#print axioms three
#print axioms children
end EHReflect.Moments.Coupled
