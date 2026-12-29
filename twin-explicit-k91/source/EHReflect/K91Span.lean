import EHReflect.K91Second
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
def source91 (a b r : ℕ) : ℝ :=
  ((r:ℝ)-1) + (if a=0 then 0 else r) + (if b=0 then 0 else r)

-- The finite recurrence, no harmonic approximation needed in the next DP.
def spanFuel91 : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0,_,_,_ => 0
  | n+1,a,b,r =>
    (source91 a b r + ∑ j ∈ range a, spanFuel91 n (a-1-j) b (r+1)
      + ∑ j ∈ range b, spanFuel91 n a j (r+1)) / (a+b+1 : ℕ)
def spanPrice91 (a b r : ℕ) := spanFuel91 (a+b+1) a b r

theorem fuel_stable91 (n a b r : ℕ) (h : a+b+1 ≤ n) :
    spanFuel91 n a b r = spanPrice91 a b r := by
  unfold spanPrice91
  induction n using Nat.strong_induction_on generalizing a b r with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show a+b+1=Nat.succ (a+b) by omega]
      simp only [spanFuel91]
      congr 1
      congr 1
      · congr 1
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        exact (ih n (by omega) _ _ _ (by omega)).trans (ih (a+b) (by omega) _ _ _ (by omega)).symm
      · apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        exact (ih n (by omega) _ _ _ (by omega)).trans (ih (a+b) (by omega) _ _ _ (by omega)).symm

theorem spanPrice91_step (a b r : ℕ) :
    spanPrice91 a b r =
    (source91 a b r + ∑ j ∈ range a, spanPrice91 (a-1-j) b (r+1)
      + ∑ j ∈ range b, spanPrice91 a j (r+1)) / (a+b+1 : ℕ) := by
  have hL : (∑ j ∈ range a, spanFuel91 (a+b) (a-1-j) b (r+1)) =
      ∑ j ∈ range a, spanPrice91 (a-1-j) b (r+1) := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    exact fuel_stable91 _ _ _ _ (by omega)
  have hR : (∑ j ∈ range b, spanFuel91 (a+b) a j (r+1)) =
      ∑ j ∈ range b, spanPrice91 a j (r+1) := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    exact fuel_stable91 _ _ _ _ (by omega)
  conv_lhs => unfold spanPrice91; rw [spanFuel91]
  rw [hL,hR]

theorem spanBound91 {F : Word → ℝ} {N : ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ l r p, grade (node l r p) ≤ N →
      |jump F l r p| ≤ B*((node l r p).length-1 : ℝ))
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1)) ≤ N) :
    |span F l r a b| ≤ B*spanPrice91 a b (node l r (a+b+1)).length := by
  have aux (p : ℕ) : ∀ (l r : Word) (a b : ℕ), a+b+1=p →
      grade (node l r p) ≤ N →
      |span F l r a b| ≤ B*spanPrice91 a b (node l r p).length := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro l r a b hp hg
      subst p
      let R := (node l r (a+b+1)).length
      have hl : ∀ j < a, |lhs F l r a b j| ≤ B*spanPrice91 (a-1-j) b (R+1) := by
        intro j hj
        have hh : grade (node (l++[j]) r (a-1-j+b+1)) ≤ N := by
          rw [node_grade] at hg ⊢
          simp only [grade,List.sum_append,List.length_append,List.sum_cons,
            List.length_cons,List.sum_nil,List.length_nil] at hg ⊢
          omega
        have hh' : (node (l++[j]) r (a-1-j+b+1)).length = R+1 := by
          simp only [R,node_len,List.length_append,List.length_cons,List.length_nil]
          omega
        simpa only [hh'] using ih _ (by omega) _ _ _ _ rfl hh
      have hr : ∀ j < b, |rhs F l r a b j| ≤ B*spanPrice91 a j (R+1) := by
        intro j hj
        have hh : grade (node l ((b-1-j)::r) (a+j+1)) ≤ N := by
          rw [node_grade] at hg ⊢
          simp only [grade,List.sum_cons,List.length_cons] at hg ⊢
          omega
        have hh' : (node l ((b-1-j)::r) (a+j+1)).length = R+1 := by
          simp only [R,node_len,List.length_append,List.length_cons,List.length_nil]
          omega
        simpa only [hh'] using ih _ (by omega) _ _ _ _ rfl hh
      have he : node (l++[a]) r b = pair l r a b := by simp [node,pair]
      have h₁ := h l (b::r) a (by change grade (pair l r a b) ≤ N; rw [pair_grade]; exact hg)
      have h₂ := h (l++[a]) r b (by rw [he,pair_grade]; exact hg)
      have h₃ := h l r (a+b+1) hg
      rw [show node l (b::r) a = pair l r a b by rfl,pair_len] at h₁
      rw [he,pair_len] at h₂
      change _ ≤ B*((↑(R+1):ℝ)-1) at h₁ h₂
      change _ ≤ B*((R:ℝ)-1) at h₃
      have h₁' : |jump F l (b::r) a| ≤ B*(if a=0 then 0 else (R:ℝ)) := by
        split
        · simp [*,jump_zero]
        · push_cast at h₁
          linarith
      have h₂' : |jump F (l++[a]) r b| ≤ B*(if b=0 then 0 else (R:ℝ)) := by
        split
        · simp [*,jump_zero]
        · push_cast at h₂
          linarith
      have H₁ := (abs_sum_le_sum_abs _ _ : |∑ j ∈ range a, lhs F l r a b j| ≤ _).trans
        (sum_le_sum (fun j hj => hl j (mem_range.mp hj)))
      have H₂ := (abs_sum_le_sum_abs _ _ : |∑ j ∈ range b, rhs F l r a b j| ≤ _).trans
        (sum_le_sum (fun j hj => hr j (mem_range.mp hj)))
      rw [← mul_sum] at H₁ H₂
      have hh : ((a:ℝ)+b+1)*|span F l r a b| ≤
          |jump F l (b::r) a| + |jump F (l++[a]) r b| +
          |jump F l r (a+b+1)| + |∑ j ∈ range a, lhs F l r a b j| +
          |∑ j ∈ range b, rhs F l r a b j| := by
        rw [← abs_of_nonneg (show 0 ≤ (a:ℝ)+b+1 by positivity), ← abs_mul,identity]
        exact (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans
            (add_le_add_right ((abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)) _)
      change |span F l r a b| ≤ B*spanPrice91 a b R
      apply le_of_mul_le_mul_left _ (show 0 < (a:ℝ)+b+1 by positivity)
      rw [spanPrice91_step]
      push_cast
      have eq (x : ℝ) : ((a:ℝ)+b+1) * (B*(x/((a:ℝ)+b+1))) = B*x := by
        field_simp
      rw [eq]
      unfold source91
      push_cast
      nlinarith only [hh,h₁',h₂',h₃,H₁,H₂]
  exact aux _ l r a b rfl hg
#print axioms spanBound91
end EHReflect.Moments.Coupled
