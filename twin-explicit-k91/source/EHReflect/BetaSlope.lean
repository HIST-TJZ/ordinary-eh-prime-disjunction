import EHReflect.BetaBump

/-! A uniform Lipschitz estimate on the full real line for the derivative after reflection. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Weighted

theorem derivativeBound (k : ℕ) (x : ℝ) :
    |deriv (deriv (approximant k)) x| ≤ Sharp.second k := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp turn_smooth
  obtain ⟨hd',_⟩ := contDiff_infty_iff_deriv.mp hc
  have hw := Four.width_pos k
  have he : deriv (approximant k) = fun t => -deriv turn (location (Four.width k) t) := by
    funext t
    have ha := ((hd (location (Four.width k) t)).hasDerivAt.comp t
      (loc_deriv (Four.width k) t)).const_mul (Four.width k)
    convert ha.deriv using 1
    field_simp
    ring
  have hh : HasDerivAt (fun t => -deriv turn (location (Four.width k) t))
      (deriv (deriv turn) (location (Four.width k) x) / Four.width k) x := by
    convert (((hd' (location (Four.width k) x)).hasDerivAt.comp x
      (loc_deriv (Four.width k) x))).neg using 1
    ring
  rw [he,hh.deriv,abs_div,abs_of_pos hw]
  exact div_le_div_of_nonneg_right (Sharp.turn_bounds _).2 hw.le

theorem changeBound (k : ℕ) (x h : ℝ) (hh : 0 < h) :
    |deriv (approximant k) x - deriv (approximant k) (x+h)| ≤ Sharp.second k*h := by
  have hd := (contDiff_infty_iff_deriv.mp (rightRegular k).smooth).2
  obtain ⟨z,_,he⟩ := exists_hasDerivAt_eq_slope (deriv (approximant k))
    (deriv (deriv (approximant k))) (show x < x+h by linarith) hd.continuous.continuousOn
    (fun t _ => ((contDiff_infty_iff_deriv.mp hd).1 t).hasDerivAt)
  have ha := derivativeBound k z
  rw [he,add_sub_cancel_left,abs_div,abs_of_pos hh,abs_sub_comm] at ha
  exact (div_le_iff₀ hh).mp ha

theorem slopeChange (k : ℕ) (x h : ℝ) (hh : 0 < h) :
    |stepDiff (slope k) h x| ≤ Sharp.second k*h := by
  obtain ⟨ha,hb⟩ := abs_le.mp (changeBound k x h hh)
  have hv := changeBound k (1-(x+h)) h hh
  rw [show 1-(x+h)+h = 1-x by ring] at hv
  obtain ⟨hu,hw⟩ := abs_le.mp hv
  unfold stepDiff slope
  apply abs_le.mpr
  constructor <;> linarith only [ha,hb,hu,hw]

#print axioms derivativeBound
#print axioms changeBound
#print axioms slopeChange

end EHReflect.Resolution.Beta
