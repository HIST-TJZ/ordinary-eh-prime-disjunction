import EHReflect.RadiusHighMin
import EHReflect.SharpHigh
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Set Finset Limit Arithmetic Path Four Mirror Tilt Tower

def splitGuard : ℝ := Four.dy 48
def splitHigh (ρ : ℝ) (r : ℕ) (a c : Pair→Parts) : Pair→ℝ :=
  (2*splitGuard*(1/3:ℝ)^r) • moment ρ (ρ/400) a c 12 +
    Four.dy r • moment (max ρ splitGuard) (ρ/400) a c 8

theorem splitHigh_nn (ρ : ℝ) (r : ℕ) (a c : Pair→Parts) (w : Pair) :
    0≤splitHigh ρ r a c w := by
  simp only [splitHigh,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact add_nonneg (mul_nonneg (by unfold splitGuard; have := Four.dy_pos 48; positivity) (moment_nn _ _ _ _ _ _))
    (mul_nonneg (Four.dy_pos _).le (moment_nn _ _ _ _ _ _))

theorem rank_geometric (n r : ℕ) (hr : r≤n) (a b : ℝ) (ha : 0≤a) (hb : 1≤b) :
    a^n≤(1/b)^r*(a*b)^n := by
  rw [mul_pow,one_div,inv_pow,← mul_assoc]
  calc
    _ = a^n*(1:ℝ) := by ring
    _ ≤ a^n*((b^r)⁻¹*b^n) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha _)
      rw [inv_mul_eq_div,le_div_iff₀ (pow_pos (by linarith) _),one_mul]
      exact pow_le_pow_right₀ hb hr
    _ = _ := by ring

theorem splitArm {a c : Pair→Parts} {ρ : ℝ} {w : Pair} {r : ℕ} {F G : ℝ→ℝ}
    (ha : Facing a c) (hρ : 0<ρ) (hw : ρ≤Limit.inner w) (hr : r≤(a w).length)
    (hl : (c w).length≤(a w).length)
    (hF : |Q F (a w)|≤(2:ℝ)^(a w).length)
    (hG : |Q G (c w)|≤(2:ℝ)^(c w).length)
    (hs : least (a w)<1 → |Q F (a w)|≤(2:ℝ)^(a w).length*(2*least (a w))) :
    |Q F (a w)*Q G (c w)|≤splitHigh ρ r a c w := by
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hl
  have hmin := hw.trans (ha w).2.1
  have hpart : ρ/400≤least (c w) := by linarith only [hw,(ha w).2.2,hρ]
  simp only [splitHigh,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [abs_mul]
  by_cases hm : least (a w)≤splitGuard
  · have hm' : least (a w)<1 := hm.trans_lt (by norm_num [splitGuard,Four.dy])
    have hh := mul_le_mul (hs hm') (hG.trans hp) (abs_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (hρ.le.trans hmin)))
    have hpow := rank_geometric (a w).length r hr 4 3 (by norm_num) (by norm_num)
    rw [moment,indicator_of_mem (show w∈{w | ρ≤least (a w) ∧ ρ/400≤least (c w)} from ⟨hmin,hpart⟩)]
    have hcost := mul_le_mul_of_nonneg_left hpow (by unfold splitGuard; have := Four.dy_pos 48; positivity : (0:ℝ)≤2*splitGuard)
    have h0 := mul_nonneg (Four.dy_pos r).le (moment_nn (max ρ splitGuard) (ρ/400) a c 8 w)
    have h4 : (2:ℝ)^(a w).length*(2:ℝ)^(a w).length=(4:ℝ)^(a w).length := by rw [← mul_pow]; norm_num
    have hb : (2:ℝ)^(a w).length*(2*least (a w))*(2:ℝ)^(a w).length ≤
        2*splitGuard*(4:ℝ)^(a w).length := by
      rw [← h4]
      calc
        _ = (2*least (a w))*((2:ℝ)^(a w).length*(2:ℝ)^(a w).length) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)
    have hb' : 2*splitGuard*(4:ℝ)^(a w).length ≤
        2*splitGuard*(1/3:ℝ)^r*(12:ℝ)^(a w).length := by
      exact hcost.trans_eq (by rw [show (4:ℝ)*3=12 by norm_num];ring)
    exact (hh.trans (hb.trans hb')).trans (le_add_of_nonneg_right h0)
  · have hh := mul_le_mul hF (hG.trans hp) (abs_nonneg _) (by positivity : 0≤(2:ℝ)^(a w).length)
    have hpow := rank_geometric (a w).length r hr 4 2 (by norm_num) (by norm_num)
    have hmax := max_le hmin (le_of_not_ge hm)
    rw [show moment (max ρ splitGuard) (ρ/400) a c 8 w=(8:ℝ)^(a w).length from by
      unfold moment;rw [indicator_of_mem (show w∈{w | max ρ splitGuard≤least (a w) ∧ ρ/400≤least (c w)} from ⟨hmax,hpart⟩)];norm_num]
    have h0 := mul_nonneg (by unfold splitGuard; have := Four.dy_pos 48; positivity : (0:ℝ)≤2*splitGuard*(1/3:ℝ)^r) (moment_nn ρ (ρ/400) a c 12 w)
    have h4 : (2:ℝ)^(a w).length*(2:ℝ)^(a w).length=(4:ℝ)^(a w).length := by rw [← mul_pow];norm_num
    rw [h4] at hh
    exact (hh.trans (by simpa [Four.dy, show (4:ℝ)*2=8 by norm_num] using hpow)).trans (le_add_of_nonneg_left h0)

theorem split_high_pair {w : Pair} {ρ : ℝ} {r : ℕ} (hρ : 0<ρ) (hw : ρ≤Limit.inner w)
    (hx : r<(first w).length ∨ r<(last w).length) (j k : ℕ) :
    |blend j k w| ≤ splitHigh ρ r first last w + splitHigh ρ r last first w := by
  rcases le_total (first w).length (last w).length with h|h
  · rw [blend,mul_comm]
    exact (splitArm reverseFacing hρ hw (by omega) h
      (approximant_Q k w.2.2 (le_refl 0)) (symQ j w.1.2 (le_refl 0))
      (fun hh => Q_approx_least w.2.2 hh k)).trans
        (le_add_of_nonneg_left (splitHigh_nn _ _ _ _ _))
  · rw [blend]
    exact (splitArm forwardFacing hρ hw (by omega) h
      (symQ j w.1.2 (le_refl 0)) (approximant_Q k w.2.2 (le_refl 0))
      (fun hh => Q_sym_least w.1.2 hh j)).trans
        (le_add_of_nonneg_right (splitHigh_nn _ _ _ _ _))
#print axioms split_high_pair
end EHReflect.Resolution.Radius
