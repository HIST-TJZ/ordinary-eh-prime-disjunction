import EHReflect.K91ExpAggregate
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid MeasureTheory

theorem parityPow91 (n : ℕ) :
    (-1:ℝ)^n = if decide (n%2=1) then -1 else 1 := by
  by_cases h : n%2=1
  · have ho : Odd n := by rw [Nat.odd_iff]; exact h
    simp [h,ho.neg_one_pow]
  · have he : Even n := by rw [Nat.even_iff]; omega
    simp [h,he.neg_one_pow]

theorem rankLaw_signed91 {c : Parts → ℝ} (hc : AllTests c) (M : ℝ)
    (r k : ℕ) (hr : 0<r) :
    rankLaw91 (integralMom (signed M c)) [] r k =
     (-1:ℝ)^r * (rankLaw91 (integralMom c) [] r k -
       M*rankLaw91 (fun _ => 1) [] r k) := by
  unfold rankLaw91
  simp only [List.nil_append,mul_div_assoc,← sub_div, mul_sum,← sum_sub_distrib,← mul_div_assoc]
  congr 1
  apply sum_congr rfl
  intro w hw
  have he : (w.map (fun i=>i-1)).length=r := by simpa using (Grid.mem.mp hw).1
  rw [signed_moment hc M (by rw [he];exact hr),he]
  ring

theorem Law_signed91 {c : Parts → ℝ} (hc : AllTests c) (M : ℝ)
    (k : ℕ) (hk : 0<k) (p : Bool) :
    Law91 (integralMom (signed M c)) [] k p =
      (if p then -1 else 1)*(Law91 (integralMom c) [] k p - M*ap91 k p) := by
  rw [← Law_const91 [] k p]
  unfold Law91 parityLaw91
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro r hr
  by_cases h : decide (r%2=1)=p
  · simp only [h,if_true]
    by_cases hz : r=0
    · subst r
      simp [rankLaw_zero91 _ _ hk.ne']
    · rw [rankLaw_signed91 hc M r k (Nat.pos_of_ne_zero hz),parityPow91,h]
  · simp [h]

theorem signedLawBound91 {c : Parts → ℝ} (hc : AllTests c) (hs : SymmetricTest c)
    {M δ : ℝ} (hδ : 0≤δ) (hd : Pointwise (error (signed M c)) δ)
    (alpha : ℕ → Bool → ℕ → ℝ) (ha : ∀ k p r,0≤alpha k p r)
    (k : ℕ) (hk : 0<k) (p : Bool) :
    Law91 (integralMom c) [] k p ≤
      ap91 k p*((if p then c [1] else 2*M-c [1]) +
        2*(k:ℝ)^2*δ*chainFee91 alpha k k p 1) := by
  have hh := aggregateMoment91 (signed_all hc M) (signed_sym hs M) hδ hd alpha ha k hk p
  rw [Law_signed91 hc M k hk p,signed_single] at hh
  have h1 := (abs_le.mp hh).1
  have h2 := (abs_le.mp hh).2
  cases p <;> simp at h1 h2 ⊢ <;> linarith only [h1,h2]

#print axioms signedLawBound91
end EHReflect.Moments.Coupled
