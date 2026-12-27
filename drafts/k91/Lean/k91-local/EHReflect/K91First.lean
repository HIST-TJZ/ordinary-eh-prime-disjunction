import EHReflect.CoupleFirst
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

def tau91 (a b : ℕ) : ℝ := if a = 0 then if b = 0 then 1 else 3/2 else if b = 0 then 3/2 else 2

theorem tau91_le (a b : ℕ) : tau91 a b ≤ 2 := by
  unfold tau91
  split <;> split <;> norm_num

theorem sharpFirst91 {F : Word → ℝ} {N : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (h : Bounded F N A 0)
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1)) ≤ N) :
    |span F l r a b| ≤ A * tau91 a b := by
  have aux (p : ℕ) : ∀ (l r : Word) (a b : ℕ), a+b+1=p →
      grade (node l r p) ≤ N → |span F l r a b| ≤ A*tau91 a b := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro l r a b hp hg
      subst p
      have hl : ∀ j < a, |lhs F l r a b j| ≤ A*tau91 (a-1-j) b := by
        intro j hj
        apply ih _ (by omega) _ _ _ _ rfl
        rw [node_grade] at hg ⊢
        simp only [grade,List.sum_append,List.length_append,List.sum_cons,
          List.length_cons,List.sum_nil,List.length_nil] at hg ⊢
        omega
      have hr : ∀ j < b, |rhs F l r a b j| ≤ A*tau91 a j := by
        intro j hj
        apply ih _ (by omega) _ _ _ _ rfl
        rw [node_grade] at hg ⊢
        simp only [grade,List.sum_cons,List.length_cons] at hg ⊢
        omega
      have he : node (l++[a]) r b = pair l r a b := by simp [node,pair]
      have h₁ := h l (b::r) a (by change grade (pair l r a b) ≤ N; rw [pair_grade]; exact hg)
      have h₂ := h (l++[a]) r b (by rw [he,pair_grade]; exact hg)
      have h₃ := h l r (a+b+1) hg
      simp only [zero_mul,add_zero] at h₁ h₂ h₃
      have H₁ := (abs_sum_le_sum_abs _ _ : |∑ j ∈ range a, lhs F l r a b j| ≤ _).trans
        (sum_le_sum (fun j hj => hl j (mem_range.mp hj)))
      have H₂ := (abs_sum_le_sum_abs _ _ : |∑ j ∈ range b, rhs F l r a b j| ≤ _).trans
        (sum_le_sum (fun j hj => hr j (mem_range.mp hj)))
      have hh : ((a:ℝ)+b+1)*|span F l r a b| ≤
          |jump F l (b::r) a| + |jump F (l++[a]) r b| +
          |jump F l r (a+b+1)| + |∑ j ∈ range a, lhs F l r a b j| +
          |∑ j ∈ range b, rhs F l r a b j| := by
        rw [← abs_of_nonneg (show 0 ≤ (a:ℝ)+b+1 by positivity), ← abs_mul,identity]
        · exact (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans
            (add_le_add_right ((abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)) _)
      apply le_of_mul_le_mul_left _ (show 0 < (a:ℝ)+b+1 by positivity)
      have summL (a b : ℕ) :
          (∑ j ∈ range (a+1), A*tau91 (a+1-1-j) b) =
            (a:ℝ)*A*(if b=0 then 3/2 else 2) + A*tau91 0 b := by
        rw [sum_range_succ]
        have hh : (∑ j ∈ range a, A*tau91 (a+1-1-j) b) =
            ∑ j ∈ range a, A*(if b=0 then 3/2 else 2) := by
          apply sum_congr rfl
          intro j hj
          have hn : a-j ≠ 0 := by have := mem_range.mp hj; omega
          simp [tau91,hn]
        rw [hh,sum_const,card_range,nsmul_eq_mul,show a+1-1-a=0 by omega]
        ring
      have summR (a b : ℕ) :
          (∑ j ∈ range (b+1), A*tau91 a j) =
            (b:ℝ)*A*(if a=0 then 3/2 else 2) + A*tau91 a 0 := by
        rw [sum_range_succ']
        have hh : (∑ j ∈ range b, A*tau91 a (j+1)) =
            ∑ j ∈ range b, A*(if a=0 then 3/2 else 2) := by
          apply sum_congr rfl
          intro j hj
          by_cases ha : a=0 <;> simp [tau91,ha]
        rw [hh,sum_const,card_range,nsmul_eq_mul]
        ring
      rcases a with _|a
      · rcases b with _|b
        · simp [tau91,jump_zero] at hh ⊢
          exact hh.trans h₃
        · rw [summR] at H₂
          simp [tau91,jump_zero] at hh H₁ H₂ h₃ ⊢
          push_cast at *
          nlinarith only [hh,H₁,H₂,h₂,h₃]
      · rcases b with _|b
        · rw [summL] at H₁
          simp [tau91,jump_zero] at hh H₁ H₂ h₃ ⊢
          push_cast at *
          nlinarith only [hh,H₁,H₂,h₁,h₃]
        · rw [summL] at H₁
          rw [summR] at H₂
          simp [tau91] at H₁ H₂ ⊢
          push_cast at *
          nlinarith only [hh,H₁,H₂,h₁,h₂,h₃]
  exact aux _ l r a b rfl hg

theorem telescope91 {F : Word → ℝ} {N R : ℕ} {T : ℝ} (ha : Anchor F) (hT : 0 ≤ T)
    (hs : ∀ (z : Word) (a b : ℕ), grade (node [] z (a+b+1)) ≤ N →
      (node [] z (a+b+1)).length ≤ R → |span F [] z a b| ≤ T)
    (w : Word) (hl : 0 < w.length) (hg : grade w ≤ N) (hr : w.length ≤ R) :
    |F w-F [0]| ≤ ((w.length:ℝ)-1)*T := by
  have aux (n : ℕ) : ∀ (w : Word), w.length = n → 0 < w.length → grade w ≤ N →
      w.length ≤ R → |F w-F [0]| ≤ ((w.length:ℝ)-1)*T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro (_|⟨a,(_|⟨b,z⟩)⟩) hn hl hg hr
      · simp at hl
      · rw [ha a,sub_self,abs_zero]
        simp
      · let t := node [] z (a+b+1)
        have he : (a::b::z).length = t.length+1 := pair_len [] z a b
        have hgt : grade t ≤ N := by rw [← pair_grade]; exact hg
        have ht := ih t.length (by omega) t rfl (by simp [t,node]) hgt (by omega)
        have hu := hs z a b hgt (by change t.length ≤ R; omega)
        rw [span,abs_sub_comm] at hu
        refine (abs_sub_le (F (a::b::z)) (F t) (F [0])).trans ?_
        rw [he,Nat.cast_succ]
        change |F (a::b::z)-F t| ≤ T at hu
        linarith only [hu,ht]
  exact aux _ w rfl hl hg hr


theorem first91 {F : Word → ℝ} {N : ℕ} {A : ℝ}
    (ha : Anchor F) (h : Bounded F N A 0) (hA : 0 ≤ A)
    (w : Word) (hl : 0 < w.length) (hg : grade w ≤ N) :
    |F w-F [0]| ≤ 2*A*((w.length:ℝ)-1) := by
  rw [mul_comm]
  apply telescope91 ha (by positivity) (N:=N) (R:=w.length) ?_ w hl hg le_rfl
  intro z a b hgt _
  exact (sharpFirst91 hA h [] z a b hgt).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (tau91_le a b) hA)

#print axioms sharpFirst91
#print axioms first91
end EHReflect.Moments.Coupled
