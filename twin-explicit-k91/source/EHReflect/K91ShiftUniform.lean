import EHReflect.K91ShiftAbs
import EHReflect.MirrorMove
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology MeasureTheory Set
open scoped ContDiff
open Resolution.Mirror

private abbrev dLocal91 : ℝ := (Resolution.K91.d:ℝ)

theorem shiftedSymE_error91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i))
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),((Arithmetic.board (S i)).switched dLocal91).eval
      (fun z=>|diff (first z) symE91 (1-(first z).sum)-Q symE91 (first z)| * |Q broadMixed91 (last z)|)≤eps := by
  have hd : 0<dLocal91 := by norm_num [dLocal91,Resolution.K91.d]
  have hd' : dLocal91≤1/12 := by norm_num [dLocal91,Resolution.K91.d]
  obtain ⟨C,hC⟩ := shiftedSymE_abs91 he hS hX
  let e := min (1/1000:ℝ) (eps/(2*(|C|+1)))
  have he0 : 0<e := by dsimp [e];positivity
  have he1 : e≤1/1000 := min_le_left _ _
  have heC : 2*e*C≤eps := by
    have H := (le_div_iff₀ (by positivity : (0:ℝ)<2*(|C|+1))).mp (min_le_right (1/1000:ℝ) (eps/(2*(|C|+1))))
    nlinarith only [H,mul_le_mul_of_nonneg_left (le_abs_self C) (show 0≤e from he0.le),he0.le]
  have hbasic := Board.switch_basic (show Tendsto (fun i=>(Arithmetic.board (S i)).X) u atTop from hS) false hd hd'
  filter_upwards [hC,hbasic.unit e he0] with i hi hs
  let R := (Arithmetic.board (S i)).switched dLocal91
  have hpos := Board.switch_pos (Arithmetic.board (S i)) hd hd'
  let E := fun t z=>|diff (first z) (deriv symE91) t*Q broadMixed91 (last z)|
  have hcont (z : Pair) : Continuous (fun t=>E t z) :=
    ((diff_cont (l:=fun _ : ℝ=>first z) continuous_const (symE_smooth91.continuous_deriv (by simp)) continuous_id).mul continuous_const).abs
  have H := interleave R E hcont he0 (fun t ht=>hi t ((abs_le.mpr ht).trans he1))
  refine (le_trans ?_ H).trans heC
  unfold Row.eval
  apply Finset.sum_le_sum
  intro b hb
  by_cases hz : R.w b=0
  · rw [hz,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (hpos b hb)
  have hsum : |1-(first (R.point b)).sum|≤e := by
    rw [abs_sub_comm]
    exact hs b hb hz
  have h := move he0 hsum
    (fun x=>(symE_smooth91.differentiable (by simp) x).hasDerivAt)
    (symE_smooth91.continuous_deriv (by simp)) (first (R.point b))
  change |diff (first (R.point b)) symE91 (1-(first (R.point b)).sum)-Q symE91 (first (R.point b))| *
      |Q broadMixed91 (last (R.point b))| ≤
    ∫ t in -e..e, |diff (first (R.point b)) (deriv symE91) t * Q broadMixed91 (last (R.point b))|
  simp_rw [abs_mul]
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
#print axioms shiftedSymE_error91
end EHReflect.Arithmetic.Frozen91
