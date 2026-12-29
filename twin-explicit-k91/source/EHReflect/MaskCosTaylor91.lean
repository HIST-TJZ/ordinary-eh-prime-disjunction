import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals
noncomputable section
namespace EHReflect.MaskFourier91
open Finset MeasureTheory Filter Set
set_option maxHeartbeats 1000000

def cterm (x : ℝ) (n : ℕ) := (-1:ℝ)^n*x^(2*n)/((2*n).factorial:ℝ)
def cpoly (x : ℝ) := ∑ n∈range 51,cterm x n
def ctail (x : ℝ) (n : ℕ) := x^(2*(n+51))/((2*(n+51)).factorial:ℝ)
theorem ctail_nn {x : ℝ} (hx : 0≤x) (n : ℕ) : 0≤ctail x n := by unfold ctail;positivity
theorem ctail_step {x : ℝ} (hx : 0≤x) (hx' : x≤20) (n : ℕ) :
    ctail x (n+1)≤ctail x n*(1/2) := by
  have hn : 2*(n+1+51)=2*(n+51)+2 := by omega
  let D := ((2*(n+51)+2:ℕ):ℝ)*((2*(n+51)+1:ℕ):ℝ)
  have hD : 0<D := by unfold D;positivity
  have hD2 : 2*x^2≤D := by unfold D;push_cast;nlinarith [sq_nonneg (20-x)]
  have he : ctail x (n+1)=ctail x n*(x^2/D) := by
    unfold ctail D
    rw [hn,Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul,pow_add]
    push_cast
    field_simp <;> ring <;> simp
  rw [he]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mpr (by linarith only [hD2])) (ctail_nn hx n)
theorem ctail_geom {x : ℝ} (hx : 0≤x) (hx' : x≤20) (n : ℕ) :
    ctail x n≤ctail x 0*(1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,←mul_assoc]
    exact (ctail_step hx hx' n).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem cterm_abs {x : ℝ} (hx : 0≤x) (n : ℕ) : |cterm x (n+51)|=ctail x n := by
  unfold cterm ctail
  rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_pow,abs_of_nonneg hx,abs_of_nonneg (by positivity : 0≤((2*(n+51)).factorial:ℝ))]

theorem cos_remainder {x : ℝ} (hx : 0≤x) (hx' : x≤20) :
    |Real.cos x-cpoly x|≤2*x^102/((102:ℕ).factorial:ℝ) := by
  have hsum : HasSum (cterm x) (Real.cos x) := Real.hasSum_cos x
  have htail := (summable_nat_add_iff 51).mpr hsum.summable
  have h := hsum.summable.sum_add_tsum_nat_add 51
  rw [hsum.tsum_eq] at h
  rw [←h,cpoly,add_sub_cancel_left]
  have hgeom := (hasSum_geometric_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num : (1:ℝ)/2<1)).mul_left (ctail x 0)
  have habs := htail.norm
  have hm := (norm_tsum_le_tsum_norm habs).trans (habs.tsum_mono hgeom.summable fun n=>by
    simpa [Real.norm_eq_abs,cterm_abs hx] using ctail_geom hx hx' n)
  rw [hgeom.tsum_eq,Real.norm_eq_abs] at hm
  norm_num [ctail] at hm ⊢
  convert hm using 1 <;> ring
#print axioms cos_remainder
end EHReflect.MaskFourier91
