import EHReflect.K497K2Base
import EHReflect.K497K1GridBound
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Set Finset Grid Radius Leibniz K497Integration.Rate
set_option maxHeartbeats 2000000

theorem square_integral_bound {f : ℝ→ℝ} (hf : Continuous f) {a b : ℝ} (hab : a<b) :
    (∫ x in a..b,f x)^2≤(b-a)*(∫ x in a..b,(f x)^2) := by
  have h := mean_square (hf.comp (continuous_id.add continuous_const : Continuous (fun x : ℝ=>x+a))) (sub_pos.mpr hab)
  change ((∫ s in (0:ℝ)..b-a,f (s+a))/(b-a))^2≤(∫ s in (0:ℝ)..b-a,(f (s+a))^2)/(b-a) at h
  rw [intervalIntegral.integral_comp_add_right (f:=f),intervalIntegral.integral_comp_add_right (f:=fun x=>f x^2),zero_add,sub_add_cancel,div_pow] at h
  have hh := (div_le_div_iff₀ (pow_pos (sub_pos.mpr hab) 2) (sub_pos.mpr hab)).mp h
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hab)
  nlinarith only [hh,(show (b-a)*(b-a)=(b-a)^2 by ring)]

theorem discrete_pair {F : ℝ→ℝ} (hF : HasTower F) {D i j : ℕ} (hD : 0 < D) (hi : 0 < i)
    (_hK : Continuous (Function.uncurry (K2 (Leibniz.D 2 F)))) :
    (1/(i:ℝ)^2)*((D:ℝ)*step (step (sample D F) i) 1 j)^2 ≤
      (1/(D:ℝ))*(∫ x in cell D j..cell D (j+1),K2 (Leibniz.D 2 F) x (x+(i:ℝ)/D)) := by
  let t : ℝ := (i:ℝ)/D
  have ht : 0<t := by unfold t;positivity
  let f := fun x : ℝ=>ddAvg (Leibniz.D 2 F) x (x+t)
  have hf : Continuous f := by
    have he : f=fun x => (Leibniz.D 1 F (x+t)-Leibniz.D 1 F x)/t := by
      funext x
      unfold f
      rw [ddAvg_eq (hF 1) (towerCont hF 2) (by linarith : x≠x+t),add_sub_cancel_left]
    rw [he]
    exact (((towerCont hF 1).comp (continuous_id.add continuous_const)).sub (towerCont hF 1)).div_const _
  have hde (x : ℝ) : HasDerivAt (fun y=>F (y+t)-F y) (t*f x) x := by
    have he : t*f x=Leibniz.D 1 F (x+t)-Leibniz.D 1 F x := by
      unfold f
      rw [ddAvg_eq (hF 1) (towerCont hF 2) (by linarith : x≠x+t),add_sub_cancel_left]
      field_simp
    rw [he]
    simpa only [mul_one] using (((hF 0 (x+t)).comp x ((hasDerivAt_id' x).add_const t)).sub (hF 0 x))
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=cell D j) (b:=cell D (j+1))
    (fun x _=>hde x) ((continuous_const.mul hf).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hI
  have he : (D:ℝ)*step (step (sample D F) i) 1 j=(i:ℝ)*(∫ x in cell D j..cell D (j+1),f x) := by
    unfold step sample cell
    have h' := congrArg (fun z=>(D:ℝ)*z) hI
    unfold t cell at h'
    push_cast at *
    rw [show (D:ℝ)*((i:ℝ)/D*(∫ x in ((j:ℝ)/D)..(((j:ℝ)+1)/D),f x))=(i:ℝ)*(∫ x in ((j:ℝ)/D)..(((j:ℝ)+1)/D),f x) by field_simp] at h'
    rw [show ((j:ℝ)+1)/D+(i:ℝ)/D=((j:ℝ)+1+(i:ℝ))/D by ring,
      show (j:ℝ)/D+(i:ℝ)/D=((j:ℝ)+(i:ℝ))/D by ring] at h'
    linarith only [h']
  rw [he,mul_pow,←mul_assoc,show (1/(i:ℝ)^2)*(i:ℝ)^2=1 by field_simp [show (i:ℝ)≠0 by positivity],one_mul]
  have h := square_integral_bound hf (cell_strict hD (Nat.lt_succ_self j))
  rw [cell_width] at h
  exact h

theorem discrete_shift {F : ℝ→ℝ} (hF : HasTower F) {D i : ℕ} (hD : 0 < D)
    (hi : 0 < i) (hi' : i < D) (hK : Continuous (Function.uncurry (K2 (Leibniz.D 2 F)))) :
    (1/(i:ℝ)^2)*(∑ j∈range (D-i),((D:ℝ)*step (step (sample D F) i) 1 j)^2)≤
      (1/(D:ℝ))*(∫ x in (0:ℝ)..1-(i:ℝ)/D,K2 (Leibniz.D 2 F) x (x+(i:ℝ)/D)) := by
  rw [mul_sum]
  have h := sum_le_sum (s:=range (D-i)) fun j _=>discrete_pair (j:=j) hF hD hi hK
  refine h.trans_eq ?_
  rw [←mul_sum]
  have hc : Continuous (fun x=>K2 (Leibniz.D 2 F) x (x+(i:ℝ)/D)) := hK.comp (continuous_id.prodMk (continuous_id.add continuous_const))
  have hg := grid_integral (hc.intervalIntegrable 0 1) hD 0 (D-i) (by omega)
  simp only [zero_add,cell_zero] at hg
  rw [←hg]
  have he : cell D (D-i)=1-(i:ℝ)/D := by unfold cell;rw [Nat.cast_sub hi'.le];field_simp
  rw [he]
#print axioms discrete_shift
end EHReflect.Resolution.K497
