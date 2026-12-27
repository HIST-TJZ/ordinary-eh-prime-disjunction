import EHReflect.PairedRough497
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
noncomputable section
namespace EHReflect.Short
open Finset
theorem rough_harm_upper497 {X w : ℕ} {v B : ℝ} {g : ℝ→ℝ}
    (hw : Window X w) (hv : 1≤v) (hX : v≤Real.log X)
    (hl : Real.log w≤2*v) (hB : 0≤B) (hg : Ends g)
    (hslope : ∀ x y : ℝ, 0≤x → 0≤y → |g x-g y|≤B*|x-y|) :
    D X w * (∑ r ∈ roughNat497 X w v, g (part v r)/r) ≤
      harm v X ∅ g 0 + B/v*(4*D X w*Real.log w)*(∑ r ∈ roughNat497 X w v, 1/(r:ℝ)) := by
  classical
  have hp : 0<v := by linarith
  let S := smooth497 X w
  let R := roughNat497 X w v
  let f := fun z : ℕ×ℕ => g (part v (z.1*z.2))/(z.1*z.2:ℕ)
  have hf : ∑ z ∈ S ×ˢ R, f z = harm v X ∅ g 0 := by
    have he := smooth_rough_sum497 (X:=X) (w:=w) (fun n=>g (part v n)/n)
    rw [harm,avoid_empty]
    simp only [zero_add]
    rw [← he]
    symm
    trans ∑ z ∈ S ×ˢ rough497 X w, f z
    · rw [← sum_filter_add_sum_filter_not (S ×ˢ rough497 X w) (fun z=>z.1*z.2≤X) f]
      suffices hz : ∑ z ∈ (S ×ˢ rough497 X w).filter (fun z=>¬z.1*z.2≤X), f z = 0 by rw [hz,add_zero]
      apply sum_eq_zero
      intro z hz
      have hn := (mem_filter.mp hz).2
      have h : X≤z.1*z.2 := by omega
      dsimp [f]
      rw [hg _ (part_big hp hX h),zero_div]
    · rw [← sum_filter_add_sum_filter_not (S ×ˢ rough497 X w) (fun z : ℕ×ℕ=>Real.log z.2≤v) f]
      have heq : (S ×ˢ rough497 X w).filter (fun z : ℕ×ℕ=>Real.log z.2≤v) = S ×ˢ R := by
        ext z
        simp [R,roughNat497,and_assoc]
      rw [heq]
      suffices hzero : ∑ z ∈ (S ×ˢ rough497 X w).filter (fun z : ℕ×ℕ=>¬Real.log z.2≤v), f z = 0 by rw [hzero,add_zero]
      apply sum_eq_zero
      intro z hz
      obtain ⟨ha,hr⟩ := mem_product.mp (mem_filter.mp hz).1
      have ha₀ : 0<(z.1:ℝ) := by exact_mod_cast (avoid_mem.mp ha).1.1
      have hr₀ : 0<(z.2:ℝ) := by exact_mod_cast (avoid_mem.mp hr).1.1
      have hh : 1≤part v (z.1*z.2) := by
        rw [part,Nat.cast_mul,Real.log_mul ha₀.ne' hr₀.ne',le_div_iff₀ hp]
        have h₁ := Real.log_natCast_nonneg z.1
        have h₂ := le_of_lt (lt_of_not_ge (mem_filter.mp hz).2)
        linarith
      exact by simp [f,hg _ hh]
  have hshift : D X w * (∑ r ∈ R, g (part v r)/r) ≤
      ∑ z ∈ S ×ˢ R, f z +
      (B/v * logWt S) * (∑ r ∈ R, 1/(r:ℝ)) := by
    change wt S * _ ≤ _
    rw [wt,sum_mul_sum,sum_product,logWt,mul_assoc, sum_mul_sum, mul_sum]
    simp_rw [mul_sum]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro r hr
    have ha₀ : 0<(a:ℝ) := by exact_mod_cast (avoid_mem.mp ha).1.1
    have hr₀ : 0<(r:ℝ) := by exact_mod_cast (avoid_mem.mp (mem_filter.mp hr).1).1.1
    have hx := part_nn hp a
    have hy := part_nn hp r
    have hpart : part v (a*r)=part v a + part v r := by rw [part,part,part,Nat.cast_mul,Real.log_mul ha₀.ne' hr₀.ne',add_div]
    have hh := le_abs_self (g (part v r)-g (part v a+part v r))
    have hs := hslope _ _ hy (add_nonneg hx hy)
    rw [show part v r - (part v a + part v r) = -part v a by ring, abs_neg,abs_of_nonneg hx] at hs
    dsimp [f]
    rw [hpart,Nat.cast_mul]
    have hc : g (part v r) ≤ g (part v a+part v r) + B*part v a := by linarith
    have hc' := div_le_div_of_nonneg_right hc (mul_pos ha₀ hr₀).le
    convert hc' using 1 <;> simp [part] <;> field_simp <;> ring
  have hlog : logWt S ≤ 4*D X w*Real.log w := by
    calc
      logWt S ≤ D X w * cost (below w) := logWt_le (avoid_down _ _) (prime_below _) (fun _ hn=>avoid_large hn)
      _ ≤ D X w * (4*Real.log w) := mul_le_mul_of_nonneg_left (cost_below _) (hw.D_pos.le)
      _ = _ := by ring
  rw [hf] at hshift
  exact hshift.trans (add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (div_nonneg hB hp.le)) (sum_nonneg fun _ _=>by positivity)) _)

#print axioms rough_harm_upper497
end EHReflect.Short
