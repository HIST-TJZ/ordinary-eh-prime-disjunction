import EHReflect.K91Law
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid

theorem partitionWeight_nn91 (w : Word) : 0 ≤ partitionWeight91 w := by
  induction w with
  | nil => simp [partitionWeight91]
  | cons a w ih =>
    exact mul_nonneg (div_nonneg (q91_nn _) (by positivity)) ih

theorem rankLaw_linear91 (F G : Word → ℝ) (a b : ℝ) (l : Word) (n k : ℕ) :
    rankLaw91 (fun w=>a*F w+b*G w) l n k =
      a*rankLaw91 F l n k+b*rankLaw91 G l n k := by
  unfold rankLaw91
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,mul_sum,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro w hw
  ring

theorem Law_linear91 (F G : Word → ℝ) (a b : ℝ) (l : Word) (k : ℕ) (p : Bool) :
    Law91 (fun w=>a*F w+b*G w) l k p =
      a*Law91 F l k p+b*Law91 G l k p := by
  unfold Law91 parityLaw91
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  split <;> simp [*,rankLaw_linear91]

theorem rankLaw_mono91 (F G : Word → ℝ) (h : ∀ w,F w≤G w)
    (l : Word) (n k : ℕ) :
    rankLaw91 F l n k≤rankLaw91 G l n k := by
  unfold rankLaw91
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro w hw
  exact mul_le_mul_of_nonneg_left (h _) (partitionWeight_nn91 _)

theorem Law_mono91 (F G : Word → ℝ) (h : ∀ w,F w≤G w)
    (l : Word) (k : ℕ) (p : Bool) :
    Law91 F l k p≤Law91 G l k p := by
  unfold Law91 parityLaw91
  apply sum_le_sum
  intro r hr
  split
  · exact rankLaw_mono91 F G h l r k
  · rfl

theorem Law_zeroMass91 (F : Word → ℝ) (l : Word) (k : ℕ) (p : Bool)
    (h : ap91 k p=0) : Law91 F l k p=0 := by
  have hmass := Law_const91 l k p
  rw [h] at hmass
  have hr (r : ℕ) : 0 ≤ rankLaw91 (fun _=>1) l r k := by
    unfold rankLaw91
    exact div_nonneg (sum_nonneg (fun w hw => by simpa using partitionWeight_nn91 w)) (by positivity)
  have hpar : ∀ r ∈ range (k+1), 0 ≤ (if decide (r%2=1)=p then rankLaw91 (fun _=>1) l r k else 0) := by
    intro r h
    split
    · exact hr r
    · rfl
  have hz (r : ℕ) (hr' : r ∈ range (k+1)) (hp : decide (r%2=1)=p) :
      rankLaw91 (fun _=>1) l r k=0 := by
    unfold Law91 parityLaw91 at hmass
    have H := single_le_sum hpar hr'
    rw [hmass,if_pos hp] at H
    exact le_antisymm H (hr r)
  unfold Law91 parityLaw91
  apply sum_eq_zero
  intro r hr'
  split
  · rename_i hp
    have H := hz r hr' hp
    have H0 : (∑ w ∈ counts r k, partitionWeight91 w)=0 := by
      unfold rankLaw91 at H
      simpa only [mul_one,div_eq_zero_iff,show (r.factorial:ℝ) ≠ 0 by positivity,or_false] using H
    have hpart (w : Word) (hw : w ∈ counts r k) : partitionWeight91 w=0 := by
      have H := single_le_sum (fun w _ => partitionWeight_nn91 w) hw
      rw [H0] at H
      exact le_antisymm H (partitionWeight_nn91 w)
    unfold rankLaw91
    rw [sum_eq_zero (fun w hw => by rw [hpart w hw,zero_mul]),zero_div]
  · rfl

#print axioms Law_zeroMass91
end EHReflect.Moments.Coupled
