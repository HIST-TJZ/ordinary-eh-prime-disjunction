import EHReflect.MarginWindow
import EHReflect.ABudgetOdd
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff
open Path Moments Moments.Completion Margin

def endpointCost (m I : ℕ) : ℝ :=
  (8+16*(I:ℝ))*(2+512*(m:ℝ))*(256/253)

theorem pairGeLocal {m : ℕ} (hm : 1 ≤ m) : 2 ≤ (2:ℕ)^m :=
  le_trans (pow_one _).symm.le (pow_le_pow_right₀ (by decide) hm)

theorem radiusLocal (m : ℕ) : rad (2^m) = Four.dy m := by
  rw [rad,Four.dy,one_div,one_div,inv_pow,Nat.cast_pow,Nat.cast_ofNat]

theorem ratioLocal {m z I : ℕ} (h : 50*z+2*I=64*m) :
    width (2^m) / band (2^z) = (Four.dy I)^2 := by
  rw [width,band,radiusLocal,radiusLocal,Four.dy,Four.dy,Four.dy,← pow_mul,← pow_mul,← pow_mul,
    Nat.mul_comm m,Nat.mul_comm z,Nat.mul_comm I,← h,pow_add]
  field_simp

theorem coverLocal {m z I : ℕ} (h : 50*z+2*I=64*m) (hz : 1 ≤ z) :
    band (2^z) ≤ 2^(2*I)*width (2^m) := by
  have h₀ := ratioLocal h
  rw [Four.dy,div_pow,one_pow,div_pow,one_pow,← pow_mul,Nat.mul_comm I] at h₀
  have h₁ := (div_eq_div_iff (band_pos (pairGeLocal hz)).ne'
    (by positivity : (2:ℝ)^(2*I) ≠ 0)).mp h₀
  linarith only [h₁]

variable {m z I : ℕ} {C : ℝ} {f : Parts → ℝ}

theorem exactEndpoint (hm : 2 ≤ (2:ℕ)^m) (hz : 1 ≤ z)
    (hrat : 50*z+2*I=64*m)
    (hf : AllTests f) (hs : SymmetricTest f) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*width (2^m))) :
    |(∫ x in band (2^z)..2*band (2^z), error f [x,1-x] - error f [1-x,x])/switchWindow (band (2^z))| ≤
      endpointCost m I*C*(Four.dy I)^2 := by
  have hz' := pairGeLocal hz
  have hp := band_pos hz'
  have ht := band_limit hz'
  have hw := width_pos hm
  have h₀ := Balanced.initial hf hs hw hC he hd (fullWidthExact m)
  have hu := local_window h₀ hf.error_all (error_tail hs) hw (width_one hm) hC hp.le
    (by linarith only [ht]) (coverLocal hrat hz)
  have hh : (8+8*((↑(2*I:ℕ)):ℝ))*Balanced.cap C (width (2^m)) ((64*m)+(64*m)) =
      (8+16*(I:ℝ))*(2+512*(m:ℝ))*C*width (2^m) := by
    unfold Balanced.cap
    push_cast
    ring
  rw [hh] at hu
  have h₃ : width (2^m) = (Four.dy I)^2*band (2^z) :=
    (div_eq_iff hp.ne').mp (ratioLocal hrat)
  have hJ := (switchWindow_bounds hp ht).1
  have hJlower : (253/256:ℝ)*band (2^z) ≤ switchWindow (band (2^z)) := by
    unfold switchWindow
    have hB := band_tiny hz'
    nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hB)]
  rw [abs_div,abs_of_pos hJ,div_le_iff₀ hJ]
  refine hu.trans ?_
  rw [h₃]
  have hnn : 0 ≤ endpointCost m I*C*(Four.dy I)^2 := by
    unfold endpointCost
    positivity
  calc
    _ = (endpointCost m I*C*(Four.dy I)^2)*((253/256:ℝ)*band (2^z)) := by
      unfold endpointCost
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hJlower hnn

#print axioms exactEndpoint
end EHReflect.Resolution.ABudget
