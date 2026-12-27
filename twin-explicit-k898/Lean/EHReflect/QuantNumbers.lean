import EHReflect.QuantThird

/-! Explicit choices of the price-sensitive dyadic scales and a generic
integer large enough for a prescribed reciprocal bound. -/
noncomputable section
namespace EHReflect.Resolution
open Path Limit

def above (x : ℝ) := ⌈x⌉₊ + 64
def binary (x : ℝ) := Nat.log 2 ⌈x⌉₊ + 1

theorem above_ge (x : ℝ) : 64 ≤ above x := Nat.le_add_left _ _
theorem above_two (x : ℝ) : 2 ≤ above x := le_trans (by decide) (above_ge x)
theorem above_le (x : ℝ) : x ≤ (above x:ℝ) := by
  apply (Nat.le_ceil x).trans
  exact_mod_cast Nat.le_add_right _ (64:ℕ)

theorem dy_binary (x : ℝ) : x * Four.dy (binary x) ≤ 1 := by
  have ht : x ≤ (2:ℝ)^binary x :=
    (Nat.le_ceil x).trans (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌈x⌉₊).le)
  unfold Four.dy
  rw [one_div,inv_pow,← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr ht

theorem rad_budget {C T x : ℝ} (hT : 0 < T) (h : C/T ≤ x) :
    C * rad (above x) ≤ T := by
  have ha := cast_pos (above_two x)
  have hc := (div_le_iff₀ hT).mp (h.trans (above_le x))
  rw [rad,← mul_div_assoc,mul_one,div_le_iff₀ ha,mul_comm T]
  exact hc

theorem rad_budget_one {T x : ℝ} (hT : 0 < T) (h : 1/T ≤ x) :
    rad (above x) ≤ T := by simpa only [one_mul] using rad_budget hT h

theorem rad_bounds {m : ℕ} (hm : 2 ≤ m) : width m ≤ rad m ∧ band m ≤ rad m := by
  have h : band m ≤ rad m :=
    (pow_le_pow_of_le_one (rad_pos hm).le (rad_one hm) (show 1 ≤ 50 by decide)).trans_eq
      (pow_one _)
  exact ⟨(width_band hm).trans h,h⟩

def precision (m p : ℕ) := above (max (1/width m) (1/width p))

theorem precision_bound {m p : ℕ} (hm : 2 ≤ m) (hp : 2 ≤ p) :
    64 ≤ precision m p ∧ rad (precision m p) ≤ width m ∧ rad (precision m p) ≤ width p :=
  ⟨above_ge _,rad_budget_one (width_pos hm) (le_max_left _ _),
    rad_budget_one (width_pos hp) (le_max_right _ _)⟩

theorem rho_const : (1-Four.rho)⁻¹ ≤ 256 := by
  have hb := one_add_mul_le_pow (show -2 ≤ Four.rho-1 by linarith [Four.rho_pos]) 128
  rw [add_sub_cancel,Four.rho_unit] at hb
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr Four.rho_lt)]
  norm_num at hb
  linarith only [hb]

def fee (P M H : ℝ) :=
  max 1 (max (max (|P*200*16*M*(3/4)^2| * 4/16^2) (Four.secondK P M))
              (max (|P*200*(5/4)| * 4) (P*H)))

theorem fee_bound (P M H : ℝ) : Four.price P M H ≤ fee P M H := by
  have he (a : ℝ) (ha : a ≤ 2) : Real.exp (a*Real.log 2) ≤ 4 := by
    have h := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha h)).trans ?_
    rw [two_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  have hu (x a : ℝ) (ha : a ≤ 2) : x * Real.exp (a*Real.log 2) ≤ |x| * 4 :=
    mul_le_mul (le_abs_self _) (he a ha) (Real.exp_pos _).le (abs_nonneg _)
  exact max_le_max le_rfl (max_le_max
    (max_le_max (div_le_div_of_nonneg_right (hu _ _ (by norm_num : (3:ℝ)/2 ≤ 2)) (by norm_num)) le_rfl)
    (max_le_max (hu _ _ (by norm_num : (5:ℝ)/4 ≤ 2)) le_rfl))

def payIndex (P M H : ℝ) := 128*binary (8*fee P M H*256^3)

theorem payIndex_bound (P M H : ℝ) : Four.charge P M H (payIndex P M H) ≤ 1/8 := by
  let x := 8*fee P M H*256^3
  have hp : 0 ≤ Four.price P M H := zero_le_one.trans (le_max_left _ _)
  have hh : 0 ≤ (1-Four.rho)⁻¹ := inv_nonneg.mpr (sub_pos.mpr Four.rho_lt).le
  have hd := Four.dy_pos (binary x)
  unfold Four.charge payIndex
  rw [← Four.dy_rho]
  calc
    _ ≤ Four.price P M H*(256*256)*Four.dy (binary x)*256 := by
      change Four.price P M H*((1-Four.rho)⁻¹*(1-Four.rho)⁻¹)*Four.dy (binary x)*(1-Four.rho)⁻¹ ≤ _
      gcongr <;> exact rho_const
    _ ≤ fee P M H*(256*256)*Four.dy (binary x)*256 := by
      gcongr
      exact fee_bound _ _ _
    _ = x * Four.dy (binary x) / 8 := by unfold x; ring
    _ ≤ 1/8 := div_le_div_of_nonneg_right (dy_binary x) (by norm_num)

theorem tailIndex_bound (B : ℝ) : 8*Four.dy (binary (64*B))*B ≤ 1/8 := by
  linarith only [dy_binary (64*B)]

#print axioms payIndex_bound
#print axioms precision_bound
end EHReflect.Resolution
