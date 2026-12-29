import EHReflect.K91PoisTable2
import EHReflect.K91PoissonTail184
import Mathlib.Analysis.SpecialFunctions.Exponential
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Filter Topology
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def expSmallLower91 : ℕ := 3108709328337796
theorem expSmallCheck91 :
    (expSmallLower91:ℚ)/2^50 ≤ ∑ j∈range 31,(65/64:ℚ)^j/j.factorial := by decide +kernel

theorem expUpperProd91 :
    2^220*(2^50)^128≤expUpperNum91*expSmallLower91^128 := by decide +kernel

def expUpper91 : ℝ := (expUpperNum91:ℝ)/2^220
theorem expUpperBound91 : Real.exp (-130)≤expUpper91 := by
  have hsum : HasSum (fun j : ℕ => (65/64:ℝ)^j/j.factorial) (Real.exp (65/64)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have h1 := hsum.summable.sum_le_tsum (range 31) (fun j _=>by positivity)
  rw [hsum.tsum_eq] at h1
  have h2 : (expSmallLower91:ℝ)/2^50≤∑ j∈range 31,(65/64:ℝ)^j/j.factorial := by
    have H := (Rat.cast_le (K:=ℝ)).mpr expSmallCheck91
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_sum,Rat.cast_ofNat] using H
  have H := pow_le_pow_left₀ (show 0≤(expSmallLower91:ℝ)/2^50 by positivity) (h2.trans h1) 128
  rw [← Real.exp_nat_mul] at H
  norm_num at H
  have hProd : (2:ℝ)^220*((2:ℝ)^50)^128≤(expUpperNum91:ℝ)*(expSmallLower91:ℝ)^128 := by exact_mod_cast expUpperProd91
  have Hprod' : (2:ℝ)^220 ≤ (expUpperNum91:ℝ)*((expSmallLower91:ℝ)/2^50)^128 := by
    rw [div_pow,←mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr hProd
  rw [Real.exp_neg,expUpper91,inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0<(2:ℝ)^220)).mpr
  rw [one_mul]
  exact Hprod'.trans (by gcongr; norm_num; exact H)

theorem poisScaledCheck91 : ∀ j : Fin 184,
    130*poisScaled91 j.val ≤ (j.val+1)*poisScaled91 (j.val+1) := by decide +kernel

theorem poisScaledStart91 : expUpperNum91*2^40 ≤ poisScaled91 0 := by decide +kernel

theorem poisScaledUpper91 (j : ℕ) (hj : j≤184) :
    Real.exp (-130)*pois91 j ≤ (poisScaled91 j:ℝ)/2^260 := by
  induction j with
  | zero =>
    simp only [pois91,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
    refine expUpperBound91.trans ?_
    unfold expUpper91
    have H : (expUpperNum91:ℝ)*2^40≤poisScaled91 0 := by exact_mod_cast poisScaledStart91
    apply (div_le_div_iff₀ (by positivity : 0<(2:ℝ)^220) (by positivity : 0<(2:ℝ)^260)).mpr
    -- use cancellation of the shared power
    rw [show (2:ℝ)^260=2^40*2^220 by rw [←pow_add]]
    nlinarith only [mul_le_mul_of_nonneg_right H (show 0≤(2:ℝ)^220 by positivity)]
  | succ j ih =>
    have hh := ih (by omega)
    have h := poisScaledCheck91 ⟨j,by omega⟩
    have hreal : (130:ℝ)*poisScaled91 j ≤ ((j:ℝ)+1)*poisScaled91 (j+1) := by exact_mod_cast h
    rw [pois_step91]
    have H := mul_le_mul_of_nonneg_right hh (show 0≤130/((j:ℝ)+1) by positivity)
    refine (show Real.exp (-130)*(pois91 j*130/((j:ℝ)+1)) ≤
      ((poisScaled91 j:ℝ)/2^260)*(130/((j:ℝ)+1)) by simpa only [mul_div_assoc,mul_assoc] using H).trans ?_
    apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^260)).mpr
    apply (le_of_mul_le_mul_left _ (show 0<(j:ℝ)+1 by positivity))
    simpa only [Nat.succ_eq_add_one] using (show ((j:ℝ)+1)*(((poisScaled91 j:ℝ)/2^260)*(130/((j:ℝ)+1))*(2:ℝ)^260) ≤
      ((j:ℝ)+1)*(poisScaled91 (j+1):ℝ) by
        have he : ((j:ℝ)+1)*(((poisScaled91 j:ℝ)/2^260)*(130/((j:ℝ)+1))*(2:ℝ)^260)=130*poisScaled91 j := by field_simp;ring
        rw [he];exact hreal)

theorem hScaledCheck91 : ∀ (k : Fin 185) (p : Bool),
    0≤hScaled91 k.val p ∧
    16*apNum91 k.val p*(treeA91 k.val p+treeC91 k.val p) ≤
      3*2^(k.val+1)*hScaled91 k.val p := by decide +kernel

theorem hScaledUpper91 (k : ℕ) (hk : k≤184) (p : Bool) :
    8*ap91 k p*(2/3)*( (treeA91 k p:ℝ)+(treeC91 k p:ℝ)) / scaleInt91 ≤
      (hScaled91 k p:ℝ)/scaleInt91 := by
  have h := (hScaledCheck91 ⟨k,by omega⟩ p).2
  have H : (16:ℝ)*(apNum91 k p:ℝ)*((treeA91 k p:ℝ)+treeC91 k p) ≤
      3*2^(k+1)*(hScaled91 k p:ℝ) := by exact_mod_cast h
  have ha : (apNum91 k p:ℝ)=ap91 k p*2^(k+1) := by
    have H := congrArg (fun q:ℚ=>(q:ℝ)) (apNum_cast91 k p)
    simpa only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,cast_apQ91] using H
  rw [ha] at H
  apply div_le_div_of_nonneg_right _ (by norm_num [scaleInt91])
  apply le_of_mul_le_mul_left _ (show 0<(3:ℝ)*2^(k+1) by positivity)
  nlinarith only [H]

theorem hScaled_nn91 (k : ℕ) (hk : k≤184) (p : Bool) :
    0≤(hScaled91 k p:ℝ) := by exact_mod_cast (hScaledCheck91 ⟨k,by omega⟩ p).1

def M2cap91 (p : Bool) : ℕ := if p then 90122 else 90090
def M3cap91 (p : Bool) : ℕ := if p then 12404366 else 12400229
def finalCap91 (p : Bool) (m : ℕ) := if m=2 then M2cap91 p else M3cap91 p

theorem totalNumericCheck91 : ∀ (p : Bool) (m : Fin 2),
    5*(∑ j∈range 184,(poisScaled91 j:ℤ)*(j+1:ℕ)^(m.val+2)*hScaled91 (j+1) p)
      + 23*(poisScaled91 184:ℤ)*(185:ℤ)^(m.val+4)*scaleInt91 ≤
    5*(finalCap91 p (m.val+2):ℤ)*2^260*scaleInt91 := by decide +kernel

#print axioms expUpperBound91
#print axioms poisScaledUpper91
#print axioms hScaledUpper91
#print axioms totalNumericCheck91
end EHReflect.Moments.Coupled
