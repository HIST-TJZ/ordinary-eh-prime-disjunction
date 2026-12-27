import EHReflect.BlockFee

/-! The marked multiplier and the uniform distance of both prime
endpoints from zero. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset Filter Topology

def multipliers : Mode → ℕ → Finset ℕ
  | .direct _, _ => {1}
  | .reverse _ d, X => (Short.below X).filter fun m =>
      part (Real.log X) m ∈ Set.Ioc d (2*d)

def factorMark : Mode → ℕ → ℕ → ℝ
  | .direct _, _, _ => 1
  | .reverse _ d, X, m => mark (Real.log X) d m

variable {o : Mode} {X m : ℕ}

theorem Allowed.loss_le (h : o.Allowed) : o.loss ≤ 1/6 := by
  cases o with
  | direct s => norm_num [loss]
  | reverse s d => simp only [loss]; unfold Allowed at h; linarith [h.2]

theorem multiplier_pos (hm : m ∈ o.multipliers X) : 0 < m := by
  cases o with
  | direct s => simp only [multipliers,mem_singleton] at hm; omega
  | reverse s d => exact (below_mem.mp (mem_filter.mp hm).1).1.pos

theorem multiplier_log (hm : m ∈ o.multipliers X) (hL : 0 < Real.log X) :
    Real.log m ≤ o.loss * Real.log X := by
  cases o with
  | direct s =>
    simp only [multipliers,mem_singleton] at hm
    simp [hm,loss]
  | reverse s d => exact (div_le_iff₀ hL).mp ((mem_filter.mp hm).2.2)

theorem Allowed.multiplier_clear (h : o.Allowed) :
    ∀ᶠ X in atTop, ∀ m ∈ o.multipliers X, clearSmall X m := by
  cases o with
  | direct s =>
    refine Eventually.of_forall fun X m hm l hl hd => ?_
    simp only [multipliers,mem_singleton] at hm
    rw [hm] at hd
    exact (prime_below _ _ hl).ne_one (Nat.eq_one_of_dvd_one hd)
  | reverse s d =>
    unfold Allowed at h
    filter_upwards [pre_ratio.eventually (gt_mem_nhds h.1),
      log_top.eventually (eventually_gt_atTop 0)] with X hw hL
    intro m hm l hl hd
    obtain ⟨hp,ha,_⟩ := mem_filter.mp hm
    obtain ⟨hq,hb⟩ := below_mem.mp hl
    have he := (Nat.prime_dvd_prime_iff_eq hq (below_mem.mp hp).1).mp hd
    subst m
    have hle : Real.log l ≤ Real.log (pre X) :=
      Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hb)
    exact (not_le_of_gt (hw.trans ha)) (div_le_div_of_nonneg_right hle hL.le)

theorem Allowed.location (h : o.Allowed) :
    ∀ᶠ X in atTop, 6 ∣ X → ∀ m ∈ o.multipliers X, o.Location X m := by
  filter_upwards [eventually_ge_atTop 36,log_top.eventually (eventually_ge_atTop
    (2*Real.log 12)),log_top.eventually (eventually_gt_atTop 0)] with X hx hl hL
  intro hX m hm
  have hp := multiplier_pos hm
  refine ⟨hx,dvd_trans (by decide) hX,hp,?_,?_⟩
  · have hm' := (multiplier_log hm hL).trans (mul_le_mul_of_nonneg_right h.loss_le hL.le)
    have h₀ : (0:ℝ) < m := by exact_mod_cast hp
    have h₁ : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hh : (12:ℝ)*m ≤ X := by
      rw [← Real.log_le_log_iff (by positivity) h₁,Real.log_mul (by norm_num) h₀.ne']
      linarith
    exact_mod_cast hh
  · intro s e
    subst o
    exact mem_singleton.mp hm

theorem Location.left_pos (h : o.Location X m) : 0 < o.leftEnd X m := by
  by_contra! hh
  have hc := h.end_bounds.1
  rw [Nat.eq_zero_of_le_zero hh,mul_zero,mul_zero] at hc
  have := h.ge
  omega

theorem Location.log_lower (h : o.Location X m) (hm : m ∈ o.multipliers X)
    (hl : 0 < Real.log X) :
    (1-o.loss) * Real.log X - Real.log 4 ≤ Real.log (o.leftEnd X m) := by
  have h₀ : (0:ℝ) < m := by exact_mod_cast h.pos
  have h₁ : (0:ℝ) < o.leftEnd X m := by exact_mod_cast h.left_pos
  have h₂ : (0:ℝ) < X := by exact_mod_cast (show 0 < X by have := h.ge; omega)
  have hh := Real.log_le_log h₂ (show (X:ℝ) ≤ 4*(m*o.leftEnd X m) by
    exact_mod_cast h.end_bounds.1)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul h₀.ne' h₁.ne'] at hh
  linarith only [hh,multiplier_log hm hl]

#print axioms Allowed.location
#print axioms Allowed.multiplier_clear
#print axioms Location.log_lower
end EHReflect.Arithmetic.Mode
