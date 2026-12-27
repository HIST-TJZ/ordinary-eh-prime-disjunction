import EHReflect.K91Parity
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

-- The recurrence is for the expected increment, not the expectation itself.
def chainCost91 (alpha : ℕ → Bool → ℕ → ℝ) (k : ℕ) (p : Bool) (r : ℕ) : ℝ :=
  alpha k p r*((r:ℝ)-1) + ∑ j ∈ range (k-1),
    |step91 k p (j+1)-alpha k p r| * spanPrice91 j (k-2-j) r

def chainFee91 (alpha : ℕ → Bool → ℕ → ℝ) : ℕ → ℕ → Bool → ℕ → ℝ
  | 0,_,_,_ => 0
  | n+1,k,p,r => chainCost91 alpha k p r + ∑ j ∈ range (k-1),
      step91 k p (j+1)*chainFee91 alpha n (k-1-j) (!p) (r+1)

def chainDrift91 (F : Word → ℝ) : ℕ → Word → ℕ → Bool → ℝ
  | 0,_,_,_ => 0
  | n+1,l,k,p => ∑ j ∈ range (k-1), step91 k p (j+1) *
      (piece F l [] (k-1) j + chainDrift91 F n (l++[j]) (k-1-j) (!p))

theorem chainFeeBound91 {F : Word → ℝ} {N : ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ l r p, grade (node l r p) ≤ N →
      |jump F l r p| ≤ B*((node l r p).length-1 : ℝ))
    (alpha : ℕ → Bool → ℕ → ℝ) (ha : ∀ k p r, 0 ≤ alpha k p r)
    (n : ℕ) (l : Word) (k : ℕ) (p : Bool)
    (hg : grade (node l [] (k-1)) ≤ N) :
    |chainDrift91 F n l k p| ≤ B*chainFee91 alpha n k p (l.length+1) := by
  induction n generalizing l k p with
  | zero => simp [chainDrift91,chainFee91]
  | succ n ih =>
    simp only [chainDrift91,chainFee91]
    simp only [mul_add,sum_add_distrib]
    have hcur := adaptiveActual91 hB (ha k p (l.length+1)) h l [] (k-1) hg
      (fun j => step91 k p (j+1))
    have hlen : (node l [] (k-1)).length=l.length+1 := by simp [node_len]
    rw [hlen] at hcur
    simp only [show k-1-1=k-2 by omega] at hcur
    change |∑ j ∈ range (k-1), step91 k p (j+1)*piece F l [] (k-1) j| ≤
      B*chainCost91 alpha k p (l.length+1) at hcur
    have hfut :
        |∑ j ∈ range (k-1), step91 k p (j+1)*chainDrift91 F n (l++[j]) (k-1-j) (!p)| ≤
          B*∑ j ∈ range (k-1), step91 k p (j+1)*chainFee91 alpha n (k-1-j) (!p) (l.length+1+1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have hg' : grade (node (l++[j]) [] (k-1-j-1)) ≤ N := by
        rw [node_grade] at hg ⊢
        simp only [grade,List.sum_append,List.length_append,List.sum_cons,List.sum_nil,
          List.length_cons,List.length_nil] at hg ⊢
        omega
      have H := ih (l++[j]) (k-1-j) (!p) hg'
      simp only [List.length_append,List.length_cons,List.length_nil] at H
      rw [abs_mul,abs_of_nonneg (step91_nn _ _ _)]
      exact (mul_le_mul_of_nonneg_left H (step91_nn _ _ _)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith only [hcur,hfut])

#print axioms chainFeeBound91
end EHReflect.Moments.Coupled
