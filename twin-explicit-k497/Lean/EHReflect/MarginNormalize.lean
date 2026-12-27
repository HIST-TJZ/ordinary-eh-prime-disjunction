import EHReflect.MarginWindow
import EHReflect.MarginCalibration

/-! Count only the scales between the physical sieve and the adjacent switching interval. -/
noncomputable section
namespace EHReflect.Resolution.Margin
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

open Weighted Separate Path Moments Moments.Completion

variable {m z I : ℕ} {C : ℝ} {f : Parts → ℝ}

theorem cover (h : 50*z+2*I=64*m) (hz : 1 ≤ z) :
    band (2^z) ≤ 2^(2*I)*width (2^m) := by
  have h₀ := ratioStep h
  rw [Four.dy,div_pow,one_pow,div_pow,one_pow,← pow_mul,Nat.mul_comm I] at h₀
  have h₁ := (div_eq_div_iff (band_pos (pairGe hz)).ne'
    (by positivity : (2:ℝ)^(2*I) ≠ 0)).mp h₀
  linarith only [h₁]

theorem endpoint (hm : 2 ≤ (2:ℕ)^m) (hz : 1 ≤ z) (hdepth : 64*m ≤ 1023)
    (hgap : I ≤ 150) (hrat : 50*z+2*I=64*m)
    (hf : AllTests f) (hs : SymmetricTest f) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*width (2^m))) :
    |(∫ x in band (2^z)..2*band (2^z), error f [x,1-x] - error f [1-x,x])/switchWindow (band (2^z))| ≤
      2^25*C*(Four.dy I)^2 := by
  have hz' := pairGe hz
  have hp := band_pos hz'
  have ht := band_limit hz'
  have hw := width_pos hm
  have h₀ := Balanced.initial hf hs hw hC he hd (full_width m)
  have hu := local_window h₀ hf.error_all (error_tail hs) hw (width_one hm) hC hp.le
    (by linarith only [ht]) (cover hrat hz)
  have h₁ : 8+8*((↑(2*I:ℕ)):ℝ) ≤ 3072 := by
    have hv : (I:ℝ) ≤ 150 := by exact_mod_cast hgap
    push_cast
    linarith only [hv]
  have h₂ := mul_le_mul h₁ (scale_cap hC hw hdepth)
    ((mul_nonneg hC hw.le).trans h₀.large) (by norm_num)
  have h₃ : width (2^m) = (Four.dy I)^2*band (2^z) :=
    (div_eq_iff hp.ne').mp (ratioStep hrat)
  obtain ⟨hJ,hJ',_⟩ := switchWindow_bounds hp ht
  rw [abs_div,abs_of_pos hJ,div_le_iff₀ hJ]
  refine (hu.trans h₂).trans ?_
  rw [h₃]
  have hh := mul_le_mul_of_nonneg_left hJ' (mul_nonneg hC (sq_nonneg (Four.dy I)))
  linarith only [hh]

#print axioms cover
#print axioms endpoint

end EHReflect.Resolution.Margin
