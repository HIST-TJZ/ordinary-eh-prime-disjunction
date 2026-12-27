import EHReflect.MarkedRows

/-! A continuous removal of the product weight on a rough patch.
The transition only costs a factor of two in the lower cutoff. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set

theorem continuous_STest {f : Parts → ℝ} (hf : Continuous f) (k : ℕ) : STest k f := by
  obtain ⟨C,hC⟩ := (compact_box k 0 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨hf.measurable,|C|,abs_nonneg _,fun l hl hb => ?_⟩
  simpa only [Real.norm_eq_abs] using (hC l ⟨hl.le,hb⟩).trans (le_abs_self C)

def ramp (u : ℝ) (l : Parts) := max 0 (min 1 ((least l-u)/u))
def inverseWeight (u : ℝ) (n : ℕ) (l : Parts) :=
  ramp u l / max (u^(n+1)) l.prod
def unweight (u : ℝ) (n : ℕ) (f : Parts → ℝ) (l : Parts) :=
  inverseWeight u n l * f l / ((n+1).factorial:ℝ)

variable {u : ℝ} {n : ℕ} {l : Parts} {f : Parts → ℝ}

theorem ramp_cont (u : ℝ) : Continuous (ramp u) :=
  continuous_const.max (continuous_const.min ((least_cont.sub continuous_const).div_const _))

theorem ramp_zero (hu : 0 < u) (h : least l ≤ u) : ramp u l = 0 := by
  unfold ramp
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) hu.le))

theorem ramp_one (hu : 0 < u) (h : 2*u ≤ least l) : ramp u l = 1 := by
  unfold ramp
  rw [min_eq_left ((le_div_iff₀ hu).mpr (by linarith)),max_eq_right zero_le_one]

theorem unweight_cont (hu : 0 < u) (n : ℕ) (hf : Continuous f) :
    Continuous (unweight u n f) := by
  have h : Continuous (inverseWeight u n) :=
    (ramp_cont u).div (continuous_const.max List.continuous_prod)
      (fun _ => (lt_of_lt_of_le (pow_pos hu (n+1)) (le_max_left _ _)).ne')
  exact (h.mul hf).div_const _

theorem unweight_nn (hu : 0 < u) (n : ℕ) (hf : ∀ l, 0 ≤ f l) (l : Parts) :
    0 ≤ unweight u n f l := by
  exact div_nonneg (mul_nonneg (div_nonneg (le_max_left _ _)
    ((pow_nonneg hu.le _).trans (le_max_left _ _))) (hf _)) (Nat.cast_nonneg _)

theorem density_reciprocal (h : u < least l) :
    density u l = 1/l.prod := by
  induction l with
  | nil => simp [density]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := lt_min_iff.mp h
    rw [density_cons,ih hl,densityAtom,sieveGate,if_pos ha,List.prod_cons,
      div_mul_div_comm,one_mul]

theorem inverse_le (hu : 0 < u) (hu' : u ≤ 1) (hl : l.length = n+1) :
    inverseWeight u n l ≤ density u l := by
  rcases le_or_gt (least l) u with h|h
  · rw [inverseWeight,ramp_zero hu h,zero_div]
    exact density_nonneg hu l
  have he := prod_least hu hu' h.le
  rw [hl] at he
  rw [inverseWeight,max_eq_right he,density_reciprocal h]
  exact div_le_div_of_nonneg_right (max_le zero_le_one (min_le_left _ _))
    ((pow_nonneg hu.le _).trans he)

theorem recover (hu : 0 < u) (hu' : u ≤ 1) (h : 2*u ≤ least l) (hl : l.length = n+1)
    (f : Parts → ℝ) : ((n+1).factorial:ℝ) * l.prod * unweight u n f l = f l := by
  have he := prod_least hu hu' (show u ≤ least l by linarith)
  rw [hl] at he
  have hp : 0 < l.prod := (pow_pos hu _).trans_le he
  rw [unweight,inverseWeight,max_eq_right he,ramp_one hu h]
  have ht : (0:ℝ) < (n+1).factorial := by positivity
  field_simp
  ring

theorem unweight_nat (hu : 0 < u) (hu' : u ≤ 1) (n : ℕ)
    (hc : Continuous f) (hf : ∀ l, 0 ≤ f l) :
    (∫ l, unweight u n f l ∂simplex n 1) ≤ natInt n u 1 f := by
  have hi : Continuous (inverseWeight u n) :=
    (ramp_cont u).div (continuous_const.max List.continuous_prod)
      (fun _ => (lt_of_lt_of_le (pow_pos hu (n+1)) (le_max_left _ _)).ne')
  unfold unweight natInt
  rw [integral_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono_ae ((continuous_STest (hi.mul hc) _).integrable le_rfl)
    (((density_test hu _).mul (continuous_STest hc _)).integrable le_rfl)
  filter_upwards [simplex_ae n 1] with l hl
  exact mul_le_mul_of_nonneg_right (inverse_le hu hu' hl.1) (hf _)

#print axioms recover
#print axioms inverse_le
end EHReflect.Limit
