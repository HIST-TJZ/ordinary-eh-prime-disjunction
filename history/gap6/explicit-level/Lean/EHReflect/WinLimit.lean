import EHReflect.EdgeLimit

/-! The finite window is (d,2d]. The left endpoint is omitted in
both arithmetic sums and the right one retained in both. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments

def pay (t : Parts) := max 0 (1 - 2*firstVal t)
def paidEdge (d : ℝ) (t : Parts) := pay t * stepAt d t
def payment (d : ℝ) := paidEdge d - paidEdge (2*d)

theorem pay_cont : Continuous pay :=
  continuous_const.max (continuous_const.sub (continuous_const.mul firstVal_cont))

theorem step_test (d : ℝ) (k : ℕ) : STest k (stepAt d) := by
  have he : stepAt d = {t | d < firstVal t}.indicator (fun _ => (1:ℝ)) := by
    funext t
    by_cases h : d < firstVal t <;> simp [stepAt,h]
  rw [he]
  exact (STest.const _ _).indicator (measurableSet_lt measurable_const firstVal_cont.measurable)

theorem paid_test (d : ℝ) (k : ℕ) : STest k (paidEdge d) :=
  (continuous_STest pay_cont k).mul (step_test d k)

theorem payment_test (d : ℝ) (k : ℕ) : STest k (payment d) :=
  (paid_test _ _).sub (paid_test _ _)

variable {d : ℝ} {a : Parts → ℝ}

theorem payment_eq (hd : 0 < d) (hd' : d ≤ 1/12) (t : Parts) :
    payment d t = (Ioc d (2*d)).indicator (fun x => 1-2*x) (firstVal t) := by
  have he : payment d t = window d (fun x => max 0 (1-2*x)) (firstVal t) := rfl
  rw [he,window_eq hd.le]
  by_cases hx : firstVal t ∈ Ioc d (2*d)
  · rw [indicator_of_mem hx,indicator_of_mem hx,max_eq_right (by linarith [hx.2])]
  rw [indicator_of_not_mem hx,indicator_of_not_mem hx]

theorem dual_payment (ha : STest 2 a) (hd : 0 < d) (hd' : d ≤ 1/12) :
    dual 1 a (payment d) = switchMoment a d := by
  rw [dual,(ha.mul (payment_test d 2)).rank_two zero_le_one le_rfl,
    intervalIntegral.integral_of_le zero_le_one,switchMoment,
    intervalIntegral.integral_of_le (by linarith : d ≤ 2*d)]
  have he : (fun x => a [x,1-x] * payment d [x,1-x]) =
      (Ioc d (2*d)).indicator (fun x => a [x,1-x] * (1-2*x)) := by
    funext x
    rw [payment_eq hd hd']
    change a [x,1-x] * (Ioc d (2*d)).indicator (fun x => 1-2*x) x = _
    by_cases hx : x ∈ Ioc d (2*d)
    · rw [indicator_of_mem hx,indicator_of_mem hx]
    rw [indicator_of_not_mem hx,indicator_of_not_mem hx,mul_zero]
  rw [he,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr
    (Ioc_subset_Ioc hd.le (by linarith : 2*d ≤ 1))]

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Parts}

theorem Realizes.window (h : Realizes u R 1 a) (ha : STest 2 a)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (hd : 0 < d) (hd' : d ≤ 1/12) :
    Tendsto (fun i => (R i).eval (payment d)) u (𝓝 (switchMoment a d)) := by
  have he (y : ℝ) : Tendsto (fun i => (R i).eval (paidEdge y)) u (𝓝 (dual 1 a (paidEdge y))) :=
    h.edge ha hp pay_cont (fun _ => le_max_left _ _) y
  have ht : dual 1 a (payment d) = dual 1 a (paidEdge d) - dual 1 a (paidEdge (2*d)) := by
    simp only [dual,payment,Pi.sub_apply,mul_sub]
    exact integral_sub ((ha.mul (paid_test _ _)).integrable le_rfl)
      ((ha.mul (paid_test _ _)).integrable le_rfl)
  rw [← dual_payment ha hd hd',ht]
  exact ((he d).sub (he (2*d))).congr fun i => (eval_sub _ _ _).symm

#print axioms Realizes.window
end EHReflect.Limit
