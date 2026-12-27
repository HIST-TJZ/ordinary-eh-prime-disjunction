import EHReflect.BernPoint

/-! A uniform L¹ estimate even when the monotone weight has discontinuities. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Finset

theorem Rise.shift_diff {w : ℝ → ℝ} (h : Rise w) {a : ℝ} (ha : 0 < a) :
    (∫ x in (0:ℝ)..1, w (x+a) - w (x-a)) ≤ 2*a := by
  have h₁ : Monotone (fun x => w (x+a)) := h.mono.comp (monotone_id.add monotone_const)
  have h₂ : Monotone (fun x => w (x-a)) := fun _ _ h' => h.mono (sub_le_sub_right h' _)
  rw [intervalIntegral.integral_sub h₁.intervalIntegrable h₂.intervalIntegrable,
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' h.mono.intervalIntegrable
      h.mono.intervalIntegrable h.mono.intervalIntegrable]
  have h₃ := interval_bound (show 1-a ≤ 1+a by linarith) (f:=w) (C:=1) (fun x _ => h.abs x)
  have h₄ := intervalIntegral.integral_nonneg_of_forall (show 0-a ≤ 0+a by linarith) (μ:=volume) h.nn
  linarith only [(abs_le.mp h₃).2,h₄]

theorem int_abs {a b : ℝ} {g : ℝ → ℝ} (h : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x => |g x|) volume a b := by simpa only [Real.norm_eq_abs] using h.norm

def bernCost (a : ℝ) (n : ℕ) : ℝ := 2*a+1/a^2*(1/n)

theorem bern_l1 {w : ℝ → ℝ} (h : Rise w) {a : ℝ} {n : ℕ} (ha : 0 < a) (hn : 0 < (n:ℝ)) :
    (∫ x in (0:ℝ)..1, |w x - bernTest n w x|) ≤ bernCost a n := by
  have h₁ : Monotone (fun x => w (x+a)) := h.mono.comp (monotone_id.add monotone_const)
  have h₂ : Monotone (fun x => w (x-a)) := fun _ _ h' => h.mono (sub_le_sub_right h' _)
  have hi₁ : IntervalIntegrable (fun x => w (x+a) - w (x-a)) volume 0 1 :=
    h₁.intervalIntegrable.sub h₂.intervalIntegrable
  have hi₂ : IntervalIntegrable (fun _ => 1/a^2*(1/n)) volume 0 1 := continuous_const.intervalIntegrable _ _
  have hi₃ : IntervalIntegrable (fun x => |w x-bernTest n w x|) volume 0 1 :=
    int_abs (h.mono.intervalIntegrable.sub ((bernTest_cont n w).intervalIntegrable _ _))
  apply (intervalIntegral.integral_mono_on zero_le_one hi₃ (hi₁.add hi₂)
    (fun x hx => bern_point h ha hn hx)).trans
  rw [intervalIntegral.integral_add hi₁ hi₂,intervalIntegral.integral_const,sub_zero,one_smul]
  exact add_le_add (h.shift_diff ha) le_rfl

theorem Rise.mul {w v : ℝ → ℝ} (h : Rise w) (g : Rise v) : Rise (fun t => w t * v t) :=
  ⟨fun x y hxy => mul_le_mul (h.mono hxy) (g.mono hxy) (g.nn x) (h.nn y),
    fun x => mul_nonneg (h.nn x) (g.nn x),fun x => mul_le_one₀ (h.le x) (g.nn x) (g.le x)⟩

theorem rise_step (a : ℝ) : Rise (fun t => if a < t then (1:ℝ) else 0) := by
  refine ⟨?_,?_,?_⟩
  · intro x y hxy
    dsimp only
    split_ifs <;> norm_num
    linarith
  · intro t; split <;> norm_num
  · intro t; split <;> norm_num

theorem rise_one : Rise (fun _ => (1:ℝ)) := ⟨monotone_const,fun _ => zero_le_one,fun _ => le_rfl⟩

#print axioms bern_l1
end EHReflect
