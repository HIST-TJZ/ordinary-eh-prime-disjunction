import EHReflect.PairedDiag497
import EHReflect.Normalized
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace EHReflect.Short
open Finset Set MeasureTheory intervalIntegral Filter Topology

def energy497 (F : ℝ→ℝ) := ∫ x in (0:ℝ)..1, (deriv F x)^2
def primitive497 (F : ℝ→ℝ) (x : ℝ) := ∫ t in (1:ℝ)..x, (deriv F t)^2

theorem energy_slope497 {F : ℝ→ℝ} {B : ℝ} {k : ℕ} (hc : SmoothCost (k+3) B F) :
    ∀ x y : ℝ, 0≤x → 0≤y → |(deriv F x)^2-(deriv F y)^2|≤2*B^2*|x-y| := by
  have hB := hc.nn
  intro x y hx hy
  have hh : |deriv F x - deriv F y| ≤ B*|x-y| := by
    rcases le_total x y with h|h
    · rw [abs_sub_comm,abs_of_nonpos (sub_nonpos.mpr h)]
      simpa only [neg_sub] using hc.down.slope hx h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hc.down.slope hy h
  rw [show (deriv F x)^2-(deriv F y)^2=(deriv F x-deriv F y)*(deriv F x+deriv F y) by ring,abs_mul]
  have hsum : |deriv F x + deriv F y|≤2*B := (abs_add_le _ _).trans (by linarith [hc.down.bound _ hx,hc.down.bound _ hy])
  have he := mul_le_mul hh hsum (abs_nonneg _) (by positivity)
  exact he.trans (le_of_eq (by ring))

theorem primitive_ends497 {F : ℝ→ℝ} {B : ℝ} {k : ℕ} (hc : SmoothCost (k+3) B F) (hF : Ends F) :
    Ends (primitive497 F) := by
  intro x hx
  unfold primitive497
  calc
    _ = ∫ t in (1:ℝ)..x, (0:ℝ) := by
      apply integral_congr
      intro t ht
      rw [uIcc_of_le hx] at ht
      change (deriv F t)^2 = 0
      rw [(hF.down hc) _ ht.1,zero_pow (by decide : (2:ℕ)≠0)]
    _ = _ := by simp

theorem primitive_cost497 {F : ℝ→ℝ} {B : ℝ} {k : ℕ} (hc : SmoothCost (k+3) B F) (hF : Ends F) :
    SmoothCost 2 (2*B^2) (primitive497 F) := by
  let g := fun x => (deriv F x)^2
  have hg : Continuous g := hc.down.cont.pow 2
  have hB := hc.nn
  have hgb : ∀ x : ℝ, 0≤x → |g x|≤B^2 := by
    intro x hx
    dsimp [g]
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc.down.bound _ hx) 2
  have hder : ∀ x, HasDerivAt (primitive497 F) (g x) x := by
    intro x
    exact integral_hasDerivAt_right (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  refine ⟨?_,g,hder,?_,fun x=>2*deriv F x*deriv (deriv F) x,?_,?_⟩
  · intro x hx
    rcases le_total 1 x with h|h
    · rw [primitive_ends497 hc hF _ h,abs_zero]; positivity
    · have hh : |primitive497 F x|≤B^2*|x-1| := by
        rw [← Real.norm_eq_abs,primitive497]
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro y hy
        rw [uIoc_of_ge h] at hy
        simpa only [Real.norm_eq_abs] using hgb y (hx.trans hy.1.le)
      have hh' : |x-1|≤1 := by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
      exact hh.trans ((mul_le_mul_of_nonneg_left hh' (sq_nonneg B)).trans (by linarith [sq_nonneg B]))
  · exact fun x hx=>(hgb _ hx).trans (by linarith [sq_nonneg B])
  · intro x
    convert (hc.down.d x).pow 2 using 1 <;> simp
  · refine ⟨(continuous_const.mul hc.down.cont).mul hc.down.down.cont,?_⟩
    intro x hx
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have hh := mul_le_mul (hc.down.bound _ hx) (hc.down.down.bound _ hx) (abs_nonneg _) hB
    nlinarith

theorem Window.paired_energy_bound497 {X w k : ℕ} (hw : Window X w)
    {v B : ℝ} {F : ℝ→ℝ} (hv : 1≤v) (hX : v≤Real.log X)
    (hl : Real.log w≤2*v) (hF : Ends F) (hc : SmoothCost (k+6) B F) :
    let e := 22*B*((66+5*Real.log w)/v + Real.log X/w)
    v/D X w*squareKernel v (large X w) F ≤
      energy497 F + (6*B^2+32*B^2*D X w)/v + 72*e*(2*B+e) := by
  let e := 22*B*((66+5*Real.log w)/v + Real.log X/w)
  let g := fun x => (deriv F x)^2
  have hb := hc.nn
  have hp : 0<v := by linarith
  have hcost : SmoothCost (k+3) B F := hc.shorten.shorten.shorten
  have hends : Ends g := by
    intro x hx
    dsimp [g]
    rw [hF.down hc _ hx]; simp
  have hs := rough_harm_upper497 hw hv hX hl (show 0≤2*B^2 by positivity) hends (energy_slope497 hcost)
  have hwgt := rough_nat_weight497 hw hv hl
  have hD := hw.D_pos
  have hL : 0<Real.log w := by linarith [hw.lower]
  have he : 2*B^2/v*(4*D X w*Real.log w)*(∑ r ∈ roughNat497 X w v, 1/(r:ℝ))≤32*B^2*D X w := by
    have hh := mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mpr hwgt)
      (show 0≤2*B^2/v*(4*D X w*Real.log w) by positivity)
    convert hh using 1 <;> field_simp <;> ring
  have hquad := rem_bound (k:=0) hv hX (primitive_ends497 hcost hF) (primitive_cost497 hcost hF) (x:=0) le_rfl
  have hder : deriv (primitive497 F)=g := by
    funext x
    exact (integral_hasDerivAt_right ((hcost.down.cont.pow 2).intervalIntegrable 1 x)
      (hcost.down.cont.pow 2).stronglyMeasurable.stronglyMeasurableAtFilter (hcost.down.cont.pow 2).continuousAt).deriv
  have hh : primitive497 F 0 = -energy497 F := by
    unfold primitive497 energy497
    exact intervalIntegral.integral_symm 0 1
  rw [rem,hder,hh,mul_neg] at hquad
  have hbound : harm v X ∅ g 0 ≤ v*energy497 F+6*B^2 := by
    have ht := le_abs_self (harm v X ∅ g 0+ -(v*energy497 F))
    linarith
  have hsum : D X w/v*(∑ r ∈ roughNat497 X w v, g (part v r)/r)≤
      energy497 F+(6*B^2+32*B^2*D X w)/v := by
    have ht := (div_le_div_iff_of_pos_right hp).mpr (show D X w*(∑ r ∈ roughNat497 X w v, g (part v r)/r)≤v*energy497 F+(6*B^2+32*B^2*D X w) by linarith)
    convert ht using 1 <;> field_simp <;> ring
  exact (hw.paired_diag_upper497 hv hX hl hF hc).trans (add_le_add_right hsum _)

#print axioms Window.paired_energy_bound497
end EHReflect.Short
