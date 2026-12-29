import EHReflect.FoldIteration
import EHReflect.SeparateCost

/-! In the moving switching window the normalized loss is linear in the ratio, times a logarithmic charge. -/
noncomputable section
namespace EHReflect.Resolution.Contraction
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

variable {m z I : ℕ} {C : ℝ} {f : Parts → ℝ}

theorem endpoint (h : Depth (2^m)) (hm : 2 ≤ (2:ℕ)^m) (hz : 1 ≤ z)
    (hrat : 50*z+2*I=64*m) (hf : AllTests f) (hs : SymmetricTest f)
    (hC : 0 ≤ C) (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*width (2^m))) :
    |(∫ x in band (2^z)..2*band (2^z), error f [x,1-x] - error f [1-x,x])/switchWindow (band (2^z))| ≤
      4*C*charge^2*(Four.dy I)^2 := by
  have hz' := pairGe hz
  have hp := band_pos hz'
  have ht := band_limit hz'
  have hr := Four.dy_pos I
  have hc := charge_pos
  have hw := width_pos hm
  have h₀ := h.flat hm hf hs hC he hd
  obtain ⟨n,hn,hc'⟩ := h
  have hu := Moments.Fold.window h₀ hf.error_all (error_tail hs) hC hp.le
      (by linarith only [ht]) hn
  have h₁ : 2*(12*(n:ℝ)+2) ≤ 3*charge := by
    push_cast at hc'
    linarith only [hc']
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (mul_nonneg (mul_nonneg hc.le hC) hw.le)
  have h₃ : width (2^m) = (Four.dy I)^2*band (2^z) :=
    (div_eq_iff hp.ne').mp (ratioStep hrat)
  obtain ⟨hJ,hJ',_⟩ := switchWindow_bounds hp ht
  rw [abs_div,abs_of_pos hJ,div_le_iff₀ hJ]
  refine (hu.trans h₂).trans ?_
  rw [h₃]
  have hh := mul_le_mul_of_nonneg_left hJ' (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hC) (sq_nonneg charge)) (sq_nonneg (Four.dy I)))
  linarith only [hh]

#print axioms endpoint
end EHReflect.Resolution.Contraction
