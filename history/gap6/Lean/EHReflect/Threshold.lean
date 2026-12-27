import EHReflect.Mertens

/-! Real-coordinate cutoffs on the logarithms of genuine primes.
The floor costs at most log 2 at every endpoint, including zero. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Filter Topology

def threshold (X : ℕ) (a : ℝ) := ⌊Real.exp (a * Real.log X)⌋₊

variable {X p : ℕ} {a : ℝ}

theorem threshold_log (X : ℕ) (ha : 0 ≤ a) :
    Real.log (threshold X a) ≤ a*Real.log X ∧
      a*Real.log X ≤ Real.log (threshold X a) + Real.log 2 := by
  let E := Real.exp (a*Real.log X)
  have h₁ : 1 ≤ E := Real.one_le_exp (mul_nonneg ha (Real.log_natCast_nonneg X))
  have h₂ : (1:ℝ) ≤ threshold X a :=
    by exact_mod_cast (show 1 ≤ threshold X a from Nat.le_floor (by rw [Nat.cast_one]; exact h₁))
  have hp : (0:ℝ) < threshold X a := by linarith
  have h₃ : (threshold X a:ℝ) ≤ E := Nat.floor_le (zero_le_one.trans h₁)
  have h₄ : E ≤ (threshold X a:ℝ) * 2 := by
    have hh : E < (threshold X a:ℝ) + 1 := Nat.lt_floor_add_one E
    linarith
  exact ⟨(Real.log_le_iff_le_exp hp).mpr h₃,
    by rw [← Real.log_mul hp.ne' (by norm_num),Real.le_log_iff_exp_le (by positivity)]; exact h₄⟩

theorem threshold_mem (hp : 0 < p) (hl : 0 < Real.log X) :
    p ≤ threshold X a ↔ part (Real.log X) p ≤ a := by
  rw [threshold,Nat.le_floor_iff (Real.exp_pos _).le,part,div_le_iff₀ hl,
    Real.log_le_iff_le_exp (by exact_mod_cast hp)]

theorem threshold_le (ha : a ≤ 1) (hx : 0 < X) : threshold X a ≤ X := by
  have h : Real.exp (a*Real.log X) ≤ (X:ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast hx)).mp
      (mul_le_of_le_one_left (Real.log_natCast_nonneg _) ha)
  exact Nat.floor_le_of_le h

theorem threshold_limit (he : OrdinaryEH) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Tendsto (fun X : ℕ => mertens (threshold X a)/Real.log X) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B,_,hb⟩ := mertens_linear he (half_pos hε)
  filter_upwards [log_top.eventually (eventually_gt_atTop 0),
    (log_top.const_mul_atTop (half_pos hε)).eventually
      (eventually_gt_atTop (B+Real.log 2))] with X hl hu
  rw [Real.dist_eq,show mertens (threshold X a) / Real.log X - a =
    (mertens (threshold X a) - a*Real.log X) / Real.log X by field_simp; ring,abs_div,abs_of_pos hl,div_lt_iff₀ hl]
  obtain ⟨h₁,h₂⟩ := threshold_log X ha
  have h₃ := h₁.trans (mul_le_of_le_one_left hl.le ha')
  refine (abs_sub_le _ (Real.log (threshold X a)) _).trans_lt ?_
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith only [hu,hb (threshold X a),h₂,mul_le_mul_of_nonneg_left h₃ (half_pos hε).le]

#print axioms threshold_limit
end EHReflect.Arithmetic
