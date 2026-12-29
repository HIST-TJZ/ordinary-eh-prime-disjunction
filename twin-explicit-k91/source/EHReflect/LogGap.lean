import EHReflect.SmoothEnd

/-! A local logarithmic quadrature estimate. We work on the unsigned
logarithmic mesh and keep a telescoping majorant. -/
noncomputable section
namespace EHReflect.Short

variable {n : ℕ} {B v a b : ℝ} {F : ℝ → ℝ}

theorem log_step (hn : 0 < n) :
    1/((n:ℝ)+1) ≤ Real.log (n+1 : ℕ) - Real.log n ∧
    Real.log (n+1 : ℕ) - Real.log n ≤ 1/(n:ℝ) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have h' : 0 < ((n:ℝ)+1)/n := by positivity
  rw [Nat.cast_add,Nat.cast_one,← Real.log_div (by positivity) h.ne']
  constructor
  · refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos h')
    field_simp
  · refine (Real.log_le_sub_one_of_pos h').trans (le_of_eq ?_)
    field_simp

theorem log_mesh (hn : 0 < n) (hv : 0 < v) (x : ℝ) :
    1/((n:ℝ)+1) ≤ v * ((x + part v (n+1))-(x + part v n)) ∧
    v * ((x + part v (n+1))-(x + part v n)) ≤ 1/(n:ℝ) := by
  rw [add_sub_add_left_eq_sub,part,part,← sub_div,mul_div_cancel₀ _ hv.ne']
  exact log_step hn

theorem reciprocal_decay (hn : 0 < n) :
    (1/(n:ℝ))^2 ≤ 2*(1/n - 1/((n:ℝ)+1)) := by
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (0:ℝ) < n := zero_lt_one.trans_le ha
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem mesh_error {k : ℕ} (h : SmoothCost (k+2) B F) (ha : 0 ≤ a) (hv : 1 ≤ v)
    (hn : 0 < n) (h₁ : 1/((n:ℝ)+1) ≤ v*(b-a)) (h₂ : v*(b-a) ≤ 1/(n:ℝ)) :
    |deriv F a / n - v * (F b-F a)| ≤ 3*B*(1/n-1/((n:ℝ)+1)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hab : a < b := by
    have hp : 0 < v*(b-a) := lt_of_lt_of_le (by positivity) h₁
    exact sub_pos.mp (pos_of_mul_pos_right hp (by linarith))
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F (deriv F) hab h.cont.continuousOn
    (fun y _ => h.d y)
  have hca := h.down.slope ha hc.1.le
  have hd := h.down.bound c (ha.trans hc.1.le)
  have hB := h.nn
  have h₃ : c-a ≤ 1/(n:ℝ) := by nlinarith [hc.2]
  have h₄ : |deriv F a - deriv F c| ≤ B * (1/n) := by
    rw [abs_sub_comm]
    exact hca.trans (mul_le_mul_of_nonneg_left h₃ hB)
  have he' := (eq_div_iff (sub_pos.mpr hab).ne').mp he
  rw [← he',show deriv F a / n - v*(deriv F c * (b-a)) =
    (deriv F a - deriv F c) * (1/n) + deriv F c * (1/n-v*(b-a)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/(n:ℝ)),
    abs_of_nonneg (sub_nonneg.mpr h₂)]
  refine (add_le_add (mul_le_mul_of_nonneg_right h₄ (by positivity))
    (mul_le_mul hd (sub_le_sub_left h₁ _) (sub_nonneg.mpr h₂) hB)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (reciprocal_decay hn) hB]

#print axioms mesh_error
end EHReflect.Short
