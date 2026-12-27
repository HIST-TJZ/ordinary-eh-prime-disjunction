import EHReflect.K497K2Point
import EHReflect.K497TurnBoxes0
noncomputable section
namespace EHReflect.Resolution.K497
open Real Set Leibniz ABudget Interval
set_option maxHeartbeats 2000000
def normalizedSlope (z : ℝ) := -(1/2:ℝ)*deriv Four.turn (z+1/2)
def zMid (i : ℕ) : ℚ := (2*(i:ℚ)+1)/400
def pointMin (z : ℚ) : ℚ := min z (1-z)
def slopeLo (z : ℚ) (k : ℕ) (r : ℚ) : ℚ :=
  let p := pBounds k r
  let q := dBounds (pointMin z) k r
  (-1:ℚ)/2 *((if z≤1/2 then p.2 else 1-p.1)+(z+1/2)*q.2)
def slopeHi (z : ℚ) (k : ℕ) (r : ℚ) : ℚ :=
  let p := pBounds k r
  let q := dBounds (pointMin z) k r
  (-1:ℚ)/2 *((if z≤1/2 then p.1 else 1-p.2)+(z+1/2)*q.1)
theorem slope_data_bound {z : ℚ} (hz : 0<z) (hz' : z<1) {k : ℕ} {r : ℚ}
    (hr : 0≤r) (hr' : r≤1)
    (he : (k:ℚ)+r=(pointMin z)⁻¹-(1-pointMin z)⁻¹)
    (hlo : 1≤expLower k r) :
    Holds (slopeLo z k r:ℝ) (slopeHi z k r:ℝ) (normalizedSlope (z:ℝ)) := by
  have hx : 0<pointMin z := by unfold pointMin;exact lt_min hz (by linarith)
  have hx' : pointMin z≤1/2 := by unfold pointMin;rcases le_total z (1/2) with h|h
    <;> linarith only [min_le_left z (1-z),min_le_right z (1-z),h]
  have h := point_bounds hx hx' hr hr' he hlo
  change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ D 1 Real.smoothTransition (pointMin z:ℝ) ∧ D 1 Real.smoothTransition (pointMin z:ℝ) ≤ _ at h
  have hz0 : 0≤(z:ℝ) := by exact_mod_cast hz.le
  have hnn : 0≤(z:ℝ)+1/2 := by linarith
  unfold slopeLo slopeHi normalizedSlope
  rw [(Sharp.turn_d _).deriv,show (z:ℝ)+1/2-1/2=z by ring]
  change Holds _ _ (-(1/2:ℝ)*(Real.smoothTransition (z:ℝ)+((z:ℝ)+1/2)*D 1 Real.smoothTransition (z:ℝ)))
  push_cast
  by_cases hz2 : z≤1/2
  · rw [if_pos hz2,if_pos hz2]
    have he : pointMin z=z := min_eq_left (by linarith only [hz2])
    -- direct point bounds with pointMin simplified
    rw [he] at h
    rw [he]
    refine ⟨?_,?_⟩ <;> linarith only [h.1,h.2.1,mul_le_mul_of_nonneg_left h.2.2.1 hnn,mul_le_mul_of_nonneg_left h.2.2.2 hnn]
  · rw [if_neg hz2,if_neg hz2]
    have he : pointMin z=1-z := min_eq_right (by linarith only [lt_of_not_ge hz2])
    rw [he] at h ⊢
    push_cast at h ⊢
    have hs := transition_sym (z:ℝ)
    have hd := transition_reflected 0 (z:ℝ)
    norm_num at hd
    rw [hd]
    refine ⟨?_,?_⟩ <;> linarith only [h.1,h.2.1,hs,hd,
      mul_le_mul_of_nonneg_left h.2.2.1 hnn,mul_le_mul_of_nonneg_left h.2.2.2 hnn]
#print axioms slope_data_bound
end EHReflect.Resolution.K497
