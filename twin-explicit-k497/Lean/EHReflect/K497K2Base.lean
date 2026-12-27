import EHReflect.K497GeneralGrid
import EHReflect.K497UnitClosed
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Set Finset Grid
set_option maxHeartbeats 2000000
def ddAvg (h : ℝ→ℝ) (x y : ℝ) := ∫ t in (0:ℝ)..1,h ((1-t)*x+t*y)
def K2 (h : ℝ→ℝ) (x y : ℝ) := (ddAvg h x y)^2
theorem ddAvg_eq {g h : ℝ→ℝ} (hg : ∀ x,HasDerivAt g (h x) x) (hh : Continuous h)
    {x y : ℝ} (hxy : x≠y) : ddAvg h x y=(g y-g x)/(y-x) := by
  have hd (t : ℝ) : HasDerivAt (fun s=>g ((1-s)*x+s*y))
      ((y-x)*h ((1-t)*x+t*y)) t := by
    have hinner := (((hasDerivAt_id' t).const_sub (1:ℝ)).mul_const x).add ((hasDerivAt_id' t).mul_const y)
    convert (hg ((1-t)*x+t*y)).comp t hinner using 1
    ring
  have hcont : Continuous (fun t=>h ((1-t)*x+t*y)) := hh.comp (by fun_prop)
  have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun t _=>hd t)
    ((continuous_const.mul hcont).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hx
  norm_num at hx
  rw [ddAvg,eq_div_iff (sub_ne_zero.mpr (Ne.symm hxy))]
  linarith only [hx]
theorem ddAvg_bound {h : ℝ→ℝ} (hh : Continuous h) {B : ℝ}
    (hB : ∀ x,|h x|≤B) (x y : ℝ) : |ddAvg h x y|≤B := by
  have hc : Continuous (fun t=>h ((1-t)*x+t*y)) := hh.comp (by fun_prop)
  unfold ddAvg
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (hc.abs.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) (fun t _=>hB _)).trans_eq (by simp))
theorem ddAvg_diff {h : ℝ→ℝ} (hh : Continuous h) {C : ℝ} (hC : 0≤C)
    (hLip : ∀ x y,|h x-h y|≤C*|x-y|) (x y u v : ℝ) :
    |ddAvg h x y-ddAvg h u v|≤C*(|x-u|+|y-v|)/2 := by
  have hc : Continuous (fun t=>h ((1-t)*x+t*y)) := hh.comp (by fun_prop)
  have hd : Continuous (fun t=>h ((1-t)*u+t*v)) := hh.comp (by fun_prop)
  unfold ddAvg
  rw [←intervalIntegral.integral_sub (hc.intervalIntegrable 0 1) (hd.intervalIntegrable 0 1)]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  have he (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      |h ((1-t)*x+t*y)-h ((1-t)*u+t*v)|≤C*((1-t)*|x-u|+t*|y-v|) := by
    refine (hLip _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [show (1-t)*x+t*y-((1-t)*u+t*v)=(1-t)*(x-u)+t*(y-v) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1])
  have hcont : Continuous (fun t=>C*((1-t)*|x-u|+t*|y-v|)) := by fun_prop
  refine (intervalIntegral.integral_mono_on (μ:=volume) zero_le_one ((hc.sub hd).abs.intervalIntegrable 0 1)
    (hcont.intervalIntegrable 0 1) he).trans_eq ?_
  have hf (t : ℝ) : HasDerivAt (fun s=>C*((s-s^2/2)*|x-u|+s^2/2*|y-v|)) (C*((1-t)*|x-u|+t*|y-v|)) t := by
    convert (((((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)).mul_const |x-u|).add
      ((((hasDerivAt_id' t).pow 2).div_const 2).mul_const |y-v|)).const_mul C) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hf t) (hcont.intervalIntegrable 0 1)]
  ring
theorem ddAvg_cont {h : ℝ→ℝ} (hh : Continuous h) {C : ℝ} (hC : 0≤C)
    (hLip : ∀ x y,|h x-h y|≤C*|x-y|) : Continuous (Function.uncurry (ddAvg h)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := ε/(C+1)
  have hδ : 0<δ := by unfold δ;positivity
  refine ⟨δ,hδ,fun q hq=>?_⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hq
  rw [Real.dist_eq]
  refine (ddAvg_diff hh hC hLip q.1 q.2 p.1 p.2).trans_lt ?_
  have h1 := (le_max_left |q.1-p.1| |q.2-p.2|).trans_lt hq
  have h2 := (le_max_right |q.1-p.1| |q.2-p.2|).trans_lt hq
  have h3 : C*(|q.1-p.1|+|q.2-p.2|)/2≤C*δ := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add h1.le h2.le) hC
    linarith only [hh]
  refine h3.trans_lt ?_
  unfold δ
  rw [←mul_div_assoc]
  exact (div_lt_iff₀ (by linarith : 0<C+1)).mpr (by nlinarith only [hε])
theorem K2_cont {h : ℝ→ℝ} (hh : Continuous h) {C : ℝ} (hC : 0≤C)
    (hLip : ∀ x y,|h x-h y|≤C*|x-y|) : Continuous (Function.uncurry (K2 h)) :=
  (ddAvg_cont hh hC hLip).pow 2
theorem K2_shift_bound {h : ℝ→ℝ} (hh : Continuous h) {B C : ℝ} (hC : 0≤C)
    (hLip : ∀ x y,|h x-h y|≤C*|x-y|) (hB : ∀ x,|h x|≤B) (x y z : ℝ) :
    |K2 h x y-K2 h x z|≤B*C*|y-z| := by
  have he := ddAvg_diff hh hC hLip x y x z
  rw [sub_self,abs_zero,zero_add] at he
  have h1 := ddAvg_bound hh hB x y
  have h2 := ddAvg_bound hh hB x z
  unfold K2
  rw [show ddAvg h x y^2-ddAvg h x z^2=(ddAvg h x y-ddAvg h x z)*(ddAvg h x y+ddAvg h x z) by ring,abs_mul]
  refine (mul_le_mul he ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _) ((abs_nonneg _).trans he)).trans_eq (by ring)
#print axioms K2_cont
#print axioms K2_shift_bound
end EHReflect.Resolution.K497
