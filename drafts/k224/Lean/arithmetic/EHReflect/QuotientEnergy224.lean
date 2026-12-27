import EHReflect.SqrtMassLimit224
import EHReflect.PairedEventual497
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit Filter Topology MeasureTheory Set
open scoped Interval
open intervalIntegral

theorem average_sq {g : ℝ→ℝ} (hg : Continuous g) {a z : ℝ} (hz : 0<z) :
    ((∫ t in a..a+z,g t)/z)^2≤(∫ t in a..a+z,(g t)^2)/z := by
  let c := (∫ t in a..a+z,g t)/z
  have hi := hg.intervalIntegrable (μ:=volume) a (a+z)
  have hj := (hg.pow 2).intervalIntegrable (μ:=volume) a (a+z)
  have hk : IntervalIntegrable (fun _ : ℝ=>c^2) volume a (a+z) := continuous_const.intervalIntegrable _ _
  have he : (∫ t in a..a+z,(g t-c)^2) =
      (∫ t in a..a+z,(g t)^2)-2*c*(∫ t in a..a+z,g t)+c^2*z := by
    calc
      _ = ∫ t in a..a+z,(g t)^2-2*c*g t+c^2 := by apply intervalIntegral.integral_congr; intro t _; ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hj.sub (hi.const_mul _)) hk,intervalIntegral.integral_sub hj (hi.const_mul _),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
        simp only [smul_eq_mul]; ring
  have hnn := intervalIntegral.integral_nonneg (μ:=volume) (show a≤a+z by linarith) (fun t _=>sq_nonneg (g t-c))
  rw [he] at hnn
  apply (le_div_iff₀ hz).mpr
  change c^2*z≤_
  have hc : c*z=∫ t in a..a+z,g t := div_mul_cancel₀ _ hz.ne'
  rw [← hc] at hnn
  nlinarith only [hnn]

def cumulative (g : ℝ→ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x,(g t)^2

theorem cumulative_bound {g : ℝ→ℝ} (hg : Continuous g) (hzero : Ends g)
    {x : ℝ} (hx : 0≤x) : 0≤cumulative g x ∧ cumulative g x≤cumulative g 1 := by
  have hnn : 0≤cumulative g x := intervalIntegral.integral_nonneg (μ:=volume) hx (fun _ _=>sq_nonneg _)
  refine ⟨hnn,?_⟩
  rcases le_or_gt x 1 with h|h
  · have he := intervalIntegral.integral_add_adjacent_intervals ((hg.pow 2).intervalIntegrable (μ:=volume) 0 x)
      ((hg.pow 2).intervalIntegrable (μ:=volume) x 1)
    have hn := intervalIntegral.integral_nonneg (μ:=volume) h (fun t _=>sq_nonneg (g t))
    unfold cumulative
    linarith only [he,hn]
  · have he := intervalIntegral.integral_add_adjacent_intervals ((hg.pow 2).intervalIntegrable (μ:=volume) 0 1)
      ((hg.pow 2).intervalIntegrable (μ:=volume) 1 x)
    have hj : (∫ t in (1:ℝ)..x,(g t)^2)=0 := by
      calc
        _ = ∫ t in (1:ℝ)..x,(0:ℝ) := by
          apply integral_congr; intro t ht
          rw [uIcc_of_le h.le] at ht
          change (g t)^2=0
          rw [hzero _ ht.1]; simp
        _ = _ := by simp
    rw [hj,add_zero] at he
    exact he.ge

theorem cumulative_cont {g : ℝ→ℝ} (hg : Continuous g) : Continuous (cumulative g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (integral_hasDerivAt_right ((hg.pow 2).intervalIntegrable (μ:=volume) 0 x)
      (hg.pow 2).stronglyMeasurable.stronglyMeasurableAtFilter (hg.pow 2).continuousAt).continuousAt

theorem averaged_energy {g : ℝ→ℝ} (hg : Continuous g) (hzero : Ends g) {z : ℝ} (hz : 0<z) :
    (∫ x in (0:ℝ)..1, ((∫ t in x..x+z,g t)/z)^2)≤cumulative g 1 := by
  let A := cumulative g
  have hA := cumulative_cont hg
  have hshift : ∀ x,(∫ t in x..x+z,(g t)^2)=A (x+z)-A x := by
    intro x
    have he := intervalIntegral.integral_add_adjacent_intervals ((hg.pow 2).intervalIntegrable (μ:=volume) 0 x)
      ((hg.pow 2).intervalIntegrable (μ:=volume) x (x+z))
    change _=A _-A _
    unfold A cumulative
    linarith only [he]
  have hG : Continuous (fun x=>∫ t in x..x+z,g t) := by
    have he : (fun x=>∫ t in x..x+z,g t) = fun x=>(∫ t in (0:ℝ)..x+z,g t)-(∫ t in (0:ℝ)..x,g t) := by
      funext x
      have hj := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ:=volume) 0 x) (hg.intervalIntegrable (μ:=volume) x (x+z))
      linarith only [hj]
    rw [he]
    have hh : Continuous (fun x=>∫ t in (0:ℝ)..x,g t) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (integral_hasDerivAt_right (hg.intervalIntegrable (μ:=volume) 0 x) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).continuousAt
    exact (hh.comp (continuous_id.add continuous_const)).sub hh
  have hcmp : (∫ x in (0:ℝ)..1, ((∫ t in x..x+z,g t)/z)^2)≤
      ∫ x in (0:ℝ)..1,(A (x+z)-A x)/z := by
    apply intervalIntegral.integral_mono_on zero_le_one ((hG.div_const _).pow 2 |>.intervalIntegrable (μ:=volume) _ _)
      (((hA.comp (continuous_id.add continuous_const)).sub hA).div_const _ |>.intervalIntegrable (μ:=volume) _ _)
    intro x _
    change _≤(A (x+z)-A x)/z
    rw [← hshift]
    exact average_sq hg hz
  apply hcmp.trans
  rw [intervalIntegral.integral_div]
  have hi : IntervalIntegrable (fun x=>A (x+z)) volume 0 1 := (hA.comp (continuous_id.add continuous_const)).intervalIntegrable (μ:=volume) _ _
  rw [intervalIntegral.integral_sub hi (hA.intervalIntegrable (μ:=volume) _ _)]
  rw [intervalIntegral.integral_comp_add_right]
  have he := intervalIntegral.integral_add_adjacent_intervals (hA.intervalIntegrable (μ:=volume) 0 z) (hA.intervalIntegrable (μ:=volume) z (1+z))
  have hf := intervalIntegral.integral_add_adjacent_intervals (hA.intervalIntegrable (μ:=volume) 0 1) (hA.intervalIntegrable (μ:=volume) 1 (1+z))
  have hnn := intervalIntegral.integral_nonneg (μ:=volume) hz.le (fun x hx=>(cumulative_bound hg hzero hx.1).1)
  have hupper : (∫ x in (1:ℝ)..1+z,A x)≤z*A 1 := by
    calc
      _ ≤ ∫ x in (1:ℝ)..1+z,A 1 := intervalIntegral.integral_mono_on (by linarith)
        (hA.intervalIntegrable (μ:=volume) _ _) (continuous_const.intervalIntegrable (μ:=volume) _ _)
        (fun x hx=>(cumulative_bound hg hzero (zero_le_one.trans hx.1)).2)
      _ = _ := by simp
  apply (div_le_iff₀ hz).mpr
  simp only [zero_add]
  change (∫ x in z..1+z,A x)-(∫ x in (0:ℝ)..1,A x)≤A 1*z
  linarith only [he,hf,hnn,hupper]

#print axioms averaged_energy
end EHReflect.Arithmetic.DirectMark224
