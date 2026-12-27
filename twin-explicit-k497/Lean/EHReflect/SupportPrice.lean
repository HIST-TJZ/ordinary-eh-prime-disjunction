import EHReflect.SupportSize
import EHReflect.SupportBill

/-! Keep absolute fourth moment constants in base two. In the auxiliary base z they cost a single power. -/
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Path Tower Tilt

variable {z : ℕ} {ρ x : ℝ}

theorem upStart (hx : Up 2 x 1047) : Up 2 (startCost x) 4268 := by
  have hv := up2 144 8 (by norm_num) (by norm_num)
  have hu := up2 16 4 (by norm_num) (by norm_num)
  exact ((hv.mul (hx.pow 4)).mul (hu.pow 18)).raise (by decide)

theorem upRun (hx : Up 2 x 1047) (k : ℕ) :
    Up 2 (fourthRun x k) (4268+7*k) := by
  induction k with
  | zero =>
    have hv := up2 144 8 (by norm_num) (by norm_num)
    exact (hv.mul (hx.pow 4)).raise (by decide)
  | succ k ih =>
    have hv := up2 36 6 (by norm_num) (by norm_num)
    exact ((upStart hx).add (hv.mul ih)).raise (by omega)

theorem upPeak (hx : Up 2 x 1047) : Up 2 (fourthPeak x) 4305 := by
  have hv := up2 18 5 (by norm_num) (by norm_num)
  exact ((upStart hx).add (hv.mul (upRun hx 4))).raise (by decide)

theorem log_price (h : Box z ρ) : Up z (Real.log (1/thread z)) 2 := by
  have hx := (h.downRad 250).pos
  have hu := log_inv_nn hx (thread_lt h).le
  refine ⟨h.base,hu,?_⟩
  rw [thread,rad,one_div_one_div,Nat.cast_pow,Real.log_pow]
  have hp := Real.log_le_sub_one_of_pos (basePos h.base)
  have hn := Real.log_nonneg (baseOne h.base)
  have hw := (h.smallConst (by norm_num : (0:ℝ) ≤ 250) (by norm_num)).mul
    (show Up z (Real.log z) 1 from ⟨h.base,hn,by rw [zpow_one];linarith⟩)
  simpa only [Nat.cast_ofNat] using hw.hi

theorem face (h : Box z ρ) : Up z (faceCost (numericRates.A/width (bulk z)) (thread z)) (-114) := by
  have hB := h.rate.div h.downWidth
  have ht := h.upRad 250
  have h₁ := h.smallConst (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₂ := h.smallConst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₃ := (hB.mul (h₂.mul ht)).mul (h₁.mul ((log_price h).pow 2))
  exact ((hB.mul (h₁.mul ht)).add h₃).raise (by decide)

theorem peak {L r a d : ℕ} (h : Adjacent.Good L r a d) :
    Up (2^d:ℕ) (fourthPeak (transitionPrice 5)) 1 :=
  toPower (upPeak upT5) h.ten (by have := h.large;omega)

#print axioms upPeak
#print axioms face
#print axioms peak

end EHReflect.Resolution.Support
