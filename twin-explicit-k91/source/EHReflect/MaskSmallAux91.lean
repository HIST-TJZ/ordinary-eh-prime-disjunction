import EHReflect.MaskFourierQ91
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import EHReflect.CubeBasic
import Mathlib.Data.Complex.Exponential
import EHReflect.MaskJTail91

-- Source block MaskEnergyInt91 (draft split retained separately)
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Complex
open scoped FourierTransform Complex ContDiff
set_option maxHeartbeats 1000000
theorem weighted_energy_int {f : ℝ→ℂ} (hC : ContDiff ℝ ∞ f)
    (hI : ∀ j≤5,Integrable (iteratedDeriv j f)) :
    Integrable (fun t=>W t*‖𝓕 f t‖^2) := by
  have hi (j : ℕ) (hj : j≤3) : Integrable (fun t=>(2*Real.pi*t)^(2*j)*‖𝓕 f t‖^2) := by
    simp_rw [←deriv_moment hC hI hj]
    exact fourier_sq_int (hI j (by omega)) (deriv_transform_integrable hC hI hj)
  convert (((hi 0 (by omega)).add ((hi 1 (by omega)).const_mul 3)).add ((hi 2 (by omega)).const_mul 3)).add (hi 3 (by omega)) using 1
  funext t
  unfold W
  simp only [Pi.add_apply]
  ring
#print axioms weighted_energy_int
end EHReflect.MaskFourier91

-- Source block MaskAngular91 (draft split retained separately)
noncomputable section
namespace EHReflect.MaskFourier91
open Filter Topology MeasureTheory Set
set_option maxHeartbeats 1000000

def kappa (x : ℝ) := 1/((1+x^2)*Real.sqrt (1+x^2))
def prim0 (x : ℝ) := x/Real.sqrt (1+x^2)
def prim1 (x : ℝ) := -1/Real.sqrt (1+x^2)

theorem kappa_nn (x : ℝ) : 0≤kappa x := by unfold kappa;positivity
theorem kappa_cont : Continuous kappa := by
  unfold kappa
  exact continuous_const.div ((continuous_const.add (continuous_id.pow 2)).mul (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))) (fun x=>by positivity)
theorem prim0_deriv (x : ℝ) : HasDerivAt prim0 (kappa x) x := by
  have h : HasDerivAt (fun x:ℝ=>1+x^2) (2*x) x := by convert (hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2) using 1 <;> simp <;> ring
  have h0 : 0<1+x^2 := by positivity
  have hs := h.sqrt h0.ne'
  convert (hasDerivAt_id x).div hs (Real.sqrt_pos.2 h0).ne' using 1
  unfold kappa
  field_simp [(Real.sqrt_pos.2 h0).ne']
  rw [show Real.sqrt (1+x^2)*(2*Real.sqrt (1+x^2))=2*(1+x^2) by nlinarith only [Real.sq_sqrt h0.le]]
  ring

theorem prim1_deriv (x : ℝ) : HasDerivAt prim1 (x*kappa x) x := by
  have h : HasDerivAt (fun x:ℝ=>1+x^2) (2*x) x := by convert (hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2) using 1 <;> simp <;> ring
  have h0 : 0<1+x^2 := by positivity
  have hs := h.sqrt h0.ne'
  convert (hasDerivAt_const x (-1:ℝ)).div hs (Real.sqrt_pos.2 h0).ne' using 1
  unfold kappa
  field_simp [(Real.sqrt_pos.2 h0).ne']
  ring

theorem prim0_limit : Tendsto prim0 atTop (𝓝 1) := by
  have hi : Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun x:ℝ=>1/Real.sqrt (1+x⁻¹^2)) atTop (𝓝 1) := by
    have hc : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h : Tendsto (fun x:ℝ=>1+x⁻¹^2) atTop (𝓝 1) := by simpa using hc.add (hi.pow 2)
    have hS : Tendsto (fun x:ℝ=>Real.sqrt (1+x⁻¹^2)) atTop (𝓝 1) := by
      simpa using (Real.continuous_sqrt.continuousAt (x:=1)).tendsto.comp h
    simpa only [Pi.div_apply,div_one] using hc.div hS (one_ne_zero: (1:ℝ)≠0)
  apply h1.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold prim0
  have he : Real.sqrt (1+x^2)=x*Real.sqrt (1+x⁻¹^2) := by
    calc
      Real.sqrt (1+x^2)=Real.sqrt (x^2*(1+x⁻¹^2)) := by congr 1;field_simp;ring
      _=x*Real.sqrt (1+x⁻¹^2) := by rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs,abs_of_pos hx]
  rw [he]
  field_simp [hx.ne',show Real.sqrt (1+x⁻¹^2)≠0 by positivity]

theorem prim1_limit : Tendsto prim1 atTop (𝓝 0) := by
  have hi : Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h : Tendsto (fun x:ℝ=>x⁻¹*prim0 x) atTop (𝓝 0) := by simpa using hi.mul prim0_limit
  have h' : Tendsto (fun x:ℝ=>-(x⁻¹*prim0 x)) atTop (𝓝 0) := by simpa using h.neg
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold prim0 prim1
  field_simp [hx.ne',show Real.sqrt (1+x^2)≠0 by positivity]

theorem kappa_half : (∫ x in Ioi (0:ℝ),kappa x)=1 := by
  have h:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (fun x _=>prim0_deriv x)
    (fun x _=>kappa_nn x) prim0_limit
  simpa [prim0] using h

theorem abs_kappa_half : (∫ x in Ioi (0:ℝ),x*kappa x)=1 := by
  have h:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (fun x _=>prim1_deriv x)
    (fun x hx=>mul_nonneg hx.le (kappa_nn x)) prim1_limit
  simpa [prim1] using h

theorem kappa_int : Integrable kappa := by
  apply integrable_inv_one_add_sq.mono' kappa_cont.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (kappa_nn _),←one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : 1≤Real.sqrt (1+x^2) := by
    calc
      1=Real.sqrt 1 := Real.sqrt_one.symm
      _≤_ := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  exact le_mul_of_one_le_right (by positivity) h1

theorem abs_kappa_int : Integrable (fun x=>|x| *kappa x) := by
  apply integrable_inv_one_add_sq.mono' (continuous_abs.mul kappa_cont).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (kappa_nn _)),←one_div]
  unfold kappa
  have h1 : |x|≤Real.sqrt (1+x^2) := by rw [←Real.sqrt_sq_eq_abs];gcongr;linarith
  have hp : 0<Real.sqrt (1+x^2) := by positivity
  calc
    |x| *(1/((1+x^2)*Real.sqrt (1+x^2)))=|x|/((1+x^2)*Real.sqrt (1+x^2)) := by ring
    _≤Real.sqrt (1+x^2)/((1+x^2)*Real.sqrt (1+x^2)) := div_le_div_of_nonneg_right h1 (by positivity)
    _=1/(1+x^2) := by field_simp [hp.ne'];ring

theorem kappa_total : (∫ x,kappa x)=2 := by
  have he : (fun x=>kappa |x|)=kappa := by funext x; simp [kappa,sq_abs]
  rw [←he,integral_comp_abs,kappa_half]
  norm_num

theorem abs_kappa_total : (∫ x,|x| *kappa x)=2 := by
  have he : (fun x=>|x| *kappa x)=(fun x=>(fun y=>y*kappa y) |x|) := by funext x;simp [kappa,sq_abs]
  rw [he]
  calc
    _=2*(∫ x in Ioi (0:ℝ),x*kappa x) := integral_comp_abs (f:=fun y=>y*kappa y)
    _=2 := by rw [abs_kappa_half];ring

theorem angular_total : (∫ t,kappa (2*Real.pi*t))=1/Real.pi := by
  rw [Measure.integral_comp_mul_left,kappa_total]
  rw [abs_of_pos (inv_pos.mpr (by positivity : 0<2*Real.pi)),smul_eq_mul]
  field_simp

theorem angular_abs_total : (∫ t,|2*Real.pi*t| *kappa (2*Real.pi*t))=1/Real.pi := by
  have h := Measure.integral_comp_mul_left (fun x:ℝ=>|x| *kappa x) (2*Real.pi)
  rw [abs_kappa_total] at h
  change _=1/Real.pi
  rw [h]
  rw [abs_of_pos (inv_pos.mpr (by positivity : 0<2*Real.pi)),smul_eq_mul]
  field_simp
theorem angular_int : Integrable (fun t=>kappa (2*Real.pi*t)) := kappa_int.comp_mul_left' (by positivity)
theorem angular_abs_int : Integrable (fun t=>|2*Real.pi*t| *kappa (2*Real.pi*t)) := abs_kappa_int.comp_mul_left' (by positivity)
#print axioms angular_total
#print axioms angular_abs_total
end EHReflect.MaskFourier91

-- Source block MaskCubeProduct91 (draft split retained separately)
noncomputable section
namespace EHReflect.MaskFourier91
open Finset MeasureTheory Set Filter
set_option maxHeartbeats 1000000

def prodG (g : ℝ→ℝ) (l : Parts) := (l.map g).prod
theorem prodG_cons (g : ℝ→ℝ) (x : ℝ) (l : Parts) : prodG g (x::l)=g x*prodG g l := rfl
theorem prodG_meas {g : ℝ→ℝ} (hg : Measurable g) : Measurable (prodG g) := by
  apply parts_by_chart
  intro a ha
  induction a with
  | nil => exact measurable_const
  | cons f a ih =>
    rw [List.forall_mem_cons] at ha
    exact (hg.comp ha.1).mul (ih ha.2)
theorem prodG_bound {g : ℝ→ℝ} {B : ℝ} (h : ∀ x∈Icc (0:ℝ) 1,|g x|≤B)
    (hB : 0≤B) {l : Parts} (hl : inBox l) : |prodG g l|≤B^l.length := by
  induction l with
  | nil => simp [prodG]
  | cons x l ih =>
    rw [show inBox (x::l)↔x∈Icc (0:ℝ) 1 ∧ inBox l from List.forall_mem_cons] at hl
    rw [prodG_cons,abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul (h x hl.1) (ih hl.2) (abs_nonneg _) hB
theorem prodG_test {g : ℝ→ℝ} (h : OneTest g) (k : ℕ) : STest k (prodG g) := by
  obtain ⟨B,hB,hg⟩:=h.bd
  exact ⟨prodG_meas h.meas,B^k,by positivity,fun l hl hb=>by rw [←hl];exact prodG_bound hg hB hb⟩
theorem prodG_int {g : ℝ→ℝ} (h : OneTest g) (n : ℕ) :
    (∫ l,prodG g l ∂cube n)=(∫ x,g x ∂unitMeasure)^n := by
  induction n with
  | zero => simp [prodG,cube]
  | succ n ih =>
    rw [(prodG_test h (n+1)).cube_split]
    simp_rw [prodG_cons,integral_const_mul,ih]
    rw [integral_mul_const,pow_succ']

def cubeMass (N : ℕ) (g : ℝ→ℝ) := ∑ n∈range N,(∫ l,prodG g l ∂cube n)/n.factorial
def cubeRank (N : ℕ) (g : ℝ→ℝ) := ∑ n∈range N,((n+1:ℕ):ℝ)*(∫ l,prodG g l ∂cube n)/n.factorial
theorem cubeMass_le {g : ℝ→ℝ} (h : OneTest g) (hg : ∀ x,0≤g x) (N : ℕ) :
    cubeMass N g≤Real.exp (∫ x,g x ∂unitMeasure) := by
  unfold cubeMass
  simp_rw [prodG_int h]
  exact Real.sum_le_exp_of_nonneg (integral_nonneg hg) N

theorem cubeRank_le {g : ℝ→ℝ} (h : OneTest g) (hg : ∀ x,0≤g x) (N : ℕ) :
    cubeRank N g≤(1+∫ x,g x ∂unitMeasure)*Real.exp (∫ x,g x ∂unitMeasure) := by
  let J:=∫ x,g x ∂unitMeasure
  have hJ : 0≤J := integral_nonneg hg
  unfold cubeRank
  simp_rw [prodG_int h]
  change (∑ n∈range N,((n+1:ℕ):ℝ)*J^n/n.factorial)≤(1+J)*Real.exp J
  have hsum (n : ℕ) : ((n+1:ℕ):ℝ)*J^n/n.factorial=J^n/n.factorial+(n:ℝ)*J^n/n.factorial := by push_cast;ring
  simp_rw [hsum,sum_add_distrib]
  have hb := Real.sum_le_exp_of_nonneg hJ N
  have h2 : (∑ n∈range N,(n:ℝ)*J^n/n.factorial)≤J*Real.exp J := by
    cases N with
    | zero => simp;positivity
    | succ N =>
      rw [sum_range_succ']
      simp only [Nat.cast_zero,zero_mul,zero_div,zero_add,add_zero]
      have he (n : ℕ) : ((n+1:ℕ):ℝ)*J^(n+1)/(n+1).factorial=J*(J^n/n.factorial) := by
        rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
        field_simp
        ring
      simp_rw [he,←mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hJ N) hJ
  calc
    _≤Real.exp J+J*Real.exp J := add_le_add hb h2
    _=(1+J)*Real.exp J := by ring
#print axioms prodG_int
#print axioms cubeRank_le
end EHReflect.MaskFourier91

-- Source block MaskCubeMoments91 (draft split retained separately)
noncomputable section
namespace EHReflect.MaskFourier91
open Finset MeasureTheory Set Filter
set_option maxHeartbeats 1000000

def moment (n j : ℕ) (g : ℝ→ℝ) := ∫ l,l.sum^j*prodG g l ∂cube n
def atom (j : ℕ) (g : ℝ→ℝ) := ∫ x,x^j*g x ∂unitMeasure

@[simp] theorem atom_zero_eq (g : ℝ→ℝ) : atom 0 g=∫ x,g x ∂unitMeasure := by simp [atom]

theorem atom_test (j : ℕ) {g : ℝ→ℝ} (hg : OneTest g) : OneTest (fun x=>x^j*g x) := by
  obtain ⟨B,hB,hb⟩:=hg.bd
  refine ⟨((continuous_id.pow j).measurable.mul hg.meas),B,hB,?_⟩
  intro x hx
  rw [abs_mul,abs_pow,abs_of_nonneg hx.1]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hx.1 hx.2) (abs_nonneg _)).trans (by simpa using hb x hx)

theorem sumBound {l : Parts} (hl : inBox l) : 0≤l.sum ∧ l.sum≤l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [show inBox (x::l)↔x∈Icc (0:ℝ) 1 ∧ inBox l from List.forall_mem_cons] at hl
    have h:=ih hl.2
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [hl.1.1,hl.1.2,h.1,h.2]

theorem moment_test (n j : ℕ) {g : ℝ→ℝ} (hg : OneTest g) :
    STest n (fun l=>l.sum^j*prodG g l) := by
  have h : STest n (fun l : Parts=>l.sum^j) := by
    refine ⟨sum_meas.pow_const j,(n:ℝ)^j,by positivity,?_⟩
    intro l hl hb
    have hh := sumBound hb
    rw [abs_pow,abs_of_nonneg hh.1,←hl]
    exact pow_le_pow_left₀ hh.1 hh.2 j
  exact h.mul (prodG_test hg n)

theorem moment_zero (n : ℕ) {g : ℝ→ℝ} (hg : OneTest g) :
    moment n 0 g=(atom 0 g)^n := by
  simp [moment,atom,prodG_int hg]

theorem moment_empty (j : ℕ) (hj : 0<j) (g : ℝ→ℝ) : moment 0 j g=0 := by
  simp [moment,cube,prodG,zero_pow hj.ne']

theorem moment_rec1 (n : ℕ) {g : ℝ→ℝ} (hg : OneTest g) :
    moment (n+1) 1 g=atom 1 g*moment n 0 g+atom 0 g*moment n 1 g := by
  unfold moment atom
  rw [(moment_test (n+1) 1 hg).cube_split]
  simp only [List.sum_cons,prodG_cons,pow_one,pow_zero,one_mul]
  have h1 : Integrable (fun l=>l.sum*prodG g l) (cube n) := by simpa using (moment_test n 1 hg).cube_integrable
  have h0 := (prodG_test hg n).cube_integrable
  have he (x : ℝ) : (∫ l,(x+l.sum)*(g x*prodG g l) ∂cube n) =
      (x*g x)*(∫ l,prodG g l ∂cube n)+g x*(∫ l,l.sum*prodG g l ∂cube n) := by
    rw [show (fun l=>(x+l.sum)*(g x*prodG g l))=(fun l=>(x*g x)*prodG g l+g x*(l.sum*prodG g l)) from by funext l;ring,
      integral_add (h0.const_mul _) (h1.const_mul _),integral_const_mul,integral_const_mul]
  simp_rw [he]
  have h1a : Integrable (fun x=>x*g x) unitMeasure := by simpa using (atom_test 1 hg).integrable
  rw [integral_add (h1a.mul_const _) (hg.integrable.mul_const _),integral_mul_const,integral_mul_const]

theorem moment_rec2 (n : ℕ) {g : ℝ→ℝ} (hg : OneTest g) :
    moment (n+1) 2 g=atom 2 g*moment n 0 g+2*atom 1 g*moment n 1 g+atom 0 g*moment n 2 g := by
  unfold moment atom
  rw [(moment_test (n+1) 2 hg).cube_split]
  simp only [List.sum_cons,prodG_cons,pow_one,pow_zero,one_mul]
  have h1 : Integrable (fun l=>l.sum*prodG g l) (cube n) := by simpa using (moment_test n 1 hg).cube_integrable
  have h0 := (prodG_test hg n).cube_integrable
  have h2 := (moment_test n 2 hg).cube_integrable
  have he (x : ℝ) : (∫ l,(x+l.sum)^2*(g x*prodG g l) ∂cube n) =
      (x^2*g x)*(∫ l,prodG g l ∂cube n)+2*(x*g x)*(∫ l,l.sum*prodG g l ∂cube n)+
        g x*(∫ l,l.sum^2*prodG g l ∂cube n) := by
    rw [show (fun l=>(x+l.sum)^2*(g x*prodG g l))=(fun l=>(x^2*g x)*prodG g l+2*(x*g x)*(l.sum*prodG g l)+g x*(l.sum^2*prodG g l)) from by funext l;ring]
    let A : Parts→ℝ := fun l=>(x^2*g x)*prodG g l
    let B : Parts→ℝ := fun l=>2*(x*g x)*(l.sum*prodG g l)
    let C : Parts→ℝ := fun l=>g x*(l.sum^2*prodG g l)
    have hA : Integrable A (cube n) := h0.const_mul _
    have hB : Integrable B (cube n) := h1.const_mul _
    have hC : Integrable C (cube n) := h2.const_mul _
    change (∫ l,A l+B l+C l ∂cube n)=_
    calc
      _=(∫ l,A l+B l ∂cube n)+∫ l,C l ∂cube n := integral_add (hA.add hB) hC
      _=(∫ l,A l ∂cube n)+(∫ l,B l ∂cube n)+∫ l,C l ∂cube n := congrArg (fun z=>z+∫ l,C l ∂cube n) (integral_add hA hB)
      _=_ := by unfold A B C;rw [integral_const_mul,integral_const_mul,integral_const_mul]

  simp_rw [he]
  have h1a : Integrable (fun x=>x*g x) unitMeasure := by simpa using (atom_test 1 hg).integrable
  have h2a := (atom_test 2 hg).integrable
  let A : ℝ→ℝ := fun x=>x^2*g x*(∫ l,prodG g l ∂cube n)
  let B : ℝ→ℝ := fun x=>2*(x*g x)*(∫ l,l.sum*prodG g l ∂cube n)
  let C : ℝ→ℝ := fun x=>g x*(∫ l,l.sum^2*prodG g l ∂cube n)
  have hA : Integrable A unitMeasure := h2a.mul_const _
  have hB : Integrable B unitMeasure := (h1a.const_mul _).mul_const _
  have hC : Integrable C unitMeasure := hg.integrable.mul_const _
  change (∫ x,A x+B x+C x ∂unitMeasure)=_
  calc
    _=(∫ x,A x+B x ∂unitMeasure)+∫ x,C x ∂unitMeasure := integral_add (hA.add hB) hC
    _=(∫ x,A x ∂unitMeasure)+(∫ x,B x ∂unitMeasure)+∫ x,C x ∂unitMeasure := congrArg (fun z=>z+∫ x,C x ∂unitMeasure) (integral_add hA hB)
    _=_ := by unfold A B C;rw [integral_mul_const,integral_mul_const,integral_const_mul,integral_mul_const]


theorem moment_first (n : ℕ) {g : ℝ→ℝ} (hg : OneTest g) :
    moment (n+1) 1 g=((n+1:ℕ):ℝ)*atom 1 g*(atom 0 g)^n := by
  induction n with
  | zero => rw [moment_rec1 0 hg,moment_zero 0 hg,moment_empty 1 (by decide)];norm_num
  | succ n ih => rw [moment_rec1 (n+1) hg,moment_zero (n+1) hg,ih];push_cast;rw [pow_succ];ring

theorem moment_second (n : ℕ) {g : ℝ→ℝ} (hg : OneTest g) :
    moment (n+2) 2 g=((n+2:ℕ):ℝ)*atom 2 g*(atom 0 g)^(n+1)+
      ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)*(atom 1 g)^2*(atom 0 g)^n := by
  induction n with
  | zero =>
    rw [moment_rec2 1 hg,moment_zero 1 hg,moment_first 0 hg,moment_rec2 0 hg,moment_zero 0 hg,
      moment_empty 1 (by decide),moment_empty 2 (by decide)]
    norm_num
    ring
  | succ n ih =>
    rw [show n+1+2=n+2+1 from by omega,moment_rec2 (n+2) hg,moment_zero (n+2) hg,
      show n+2=n+1+1 from rfl,moment_first (n+1) hg,ih]
    push_cast
    simp_rw [pow_succ]
    ring
def cubeMoment (N j : ℕ) (g : ℝ→ℝ) := ∑ n∈range N,moment n j g/n.factorial

theorem atom_nn {g : ℝ→ℝ} (hg : ∀ x,0≤g x) (j : ℕ) : 0≤atom j g := by
  apply integral_nonneg_of_ae
  unfold unitMeasure
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_nonneg (pow_nonneg hx.1.le _) (hg _)

theorem cubeMoment1_le {g : ℝ→ℝ} (h : OneTest g) (hg : ∀ x,0≤g x) (N : ℕ) :
    cubeMoment N 1 g≤atom 1 g*Real.exp (atom 0 g) := by
  have h0 := atom_nn hg 0
  have h1 := atom_nn hg 1
  unfold cubeMoment
  cases N with
  | zero => simp; positivity
  | succ N =>
    rw [sum_range_succ']
    simp only [moment_empty 1 (by decide),zero_div,add_zero]
    have he (n : ℕ) : moment (n+1) 1 g/(n+1).factorial=atom 1 g*((atom 0 g)^n/n.factorial) := by
      rw [moment_first n h,Nat.factorial_succ,Nat.cast_mul]
      field_simp
      ring
    simp_rw [he,←mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg h0 N) h1

theorem cubeMoment2_le {g : ℝ→ℝ} (h : OneTest g) (hg : ∀ x,0≤g x) (N : ℕ) :
    cubeMoment N 2 g≤(atom 2 g+(atom 1 g)^2)*Real.exp (atom 0 g) := by
  have h0 := atom_nn hg 0
  have h1 := atom_nn hg 1
  have h2 := atom_nn hg 2
  have he1 : moment 1 2 g=atom 2 g := by
    rw [moment_rec2 0 h,moment_zero 0 h,moment_empty 1 (by decide),moment_empty 2 (by decide)]
    ring
  unfold cubeMoment
  cases N with
  | zero => simp; positivity
  | succ N =>
    rw [sum_range_succ']
    simp only [moment_empty 2 (by decide),zero_div,add_zero]
    cases N with
    | zero => simp; positivity
    | succ N =>
      rw [sum_range_succ']
      simp only [he1,Nat.factorial_one,Nat.cast_one,div_one]
      have he (n : ℕ) : moment (n+2) 2 g/(n+2).factorial=
          atom 2 g*((atom 0 g)^(n+1)/(n+1).factorial)+(atom 1 g)^2*((atom 0 g)^n/n.factorial) := by
        rw [moment_second n h,Nat.factorial_succ (n+1),Nat.cast_mul,Nat.factorial_succ n,Nat.cast_mul]
        field_simp
        ring
      simp_rw [he,sum_add_distrib,←mul_sum]
      have hExp := Real.sum_le_exp_of_nonneg h0 (N+1)
      rw [sum_range_succ'] at hExp
      simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at hExp
      have hA := mul_le_mul_of_nonneg_left hExp h2
      have hB := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg h0 N) (sq_nonneg (atom 1 g))
      norm_num at *
      nlinarith only [hA,hB]

#print axioms moment_first
#print axioms moment_second
end EHReflect.MaskFourier91

-- Source block MaskPhaseJ91 (draft split retained separately)
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Complex Set Finset
open scoped Complex
set_option maxHeartbeats 1000000

theorem phase_one_norm (x t : ℝ) : ‖1-phaseInv x t‖≤2 := by
  calc
    _≤‖(1:ℂ)‖+‖phaseInv x t‖:=norm_sub_le _ _
    _=2:=by rw [norm_one,phaseInv_norm];norm_num
theorem phase_normSq (x t : ℝ) : ‖1-phaseInv x t‖^2=2-2*Real.cos (2*Real.pi*x*t) := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [phaseInv,Complex.exp_re,Complex.exp_im]
  nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi*x*t)]
theorem phase_four (x t : ℝ) : ‖1-phaseInv x t‖^4=4*(1-Real.cos (2*Real.pi*x*t))^2 := by
  rw [show (4:ℕ)=2*2 by norm_num,pow_mul,phase_normSq]
  ring
#print axioms phase_four
end EHReflect.MaskFourier91
