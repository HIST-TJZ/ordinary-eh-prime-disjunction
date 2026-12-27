import EHReflect.K497K2Points0
import EHReflect.K497K2Cur0
import EHReflect.K497K2DataMatch
noncomputable section
namespace EHReflect.Resolution.K497
open Set ABudget
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem normalized_0 (i : ℕ) (hl : 0 ≤ i) (hu : i < 20) :
    ((k2Plo i:ℝ)/(k2S:ℝ)≤normalizedSlope (zMid i:ℝ) ∧
     normalizedSlope (zMid i:ℝ)≤(k2Phi i:ℝ)/(k2S:ℝ)) ∧
    (∀ x : ℝ, (i:ℝ)/200 ≤ x → x ≤ ((i:ℝ)+1)/200 → |turnPoly x| ≤ (k2Tcur i:ℝ)/10) := by
  interval_cases i
  · have hL : k2Plo 0=(-1:ℤ) := by decide
    have hH : k2Phi 0=(0:ℤ) := by decide
    have hC : k2Tcur 0=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_0 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_0 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 1=(-1:ℤ) := by decide
    have hH : k2Phi 1=(0:ℤ) := by decide
    have hC : k2Tcur 1=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_1 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_1 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 2=(-1:ℤ) := by decide
    have hH : k2Phi 2=(0:ℤ) := by decide
    have hC : k2Tcur 2=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_2 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_2 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 3=(-1:ℤ) := by decide
    have hH : k2Phi 3=(0:ℤ) := by decide
    have hC : k2Tcur 3=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_3 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_3 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 4=(-1:ℤ) := by decide
    have hH : k2Phi 4=(0:ℤ) := by decide
    have hC : k2Tcur 4=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_4 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_4 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 5=(-1:ℤ) := by decide
    have hH : k2Phi 5=(0:ℤ) := by decide
    have hC : k2Tcur 5=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_5 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_5 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 6=(-1:ℤ) := by decide
    have hH : k2Phi 6=(0:ℤ) := by decide
    have hC : k2Tcur 6=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_6 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_6 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 7=(-1:ℤ) := by decide
    have hH : k2Phi 7=(0:ℤ) := by decide
    have hC : k2Tcur 7=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_7 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_7 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 8=(-1:ℤ) := by decide
    have hH : k2Phi 8=(0:ℤ) := by decide
    have hC : k2Tcur 8=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_8 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_8 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 9=(-1:ℤ) := by decide
    have hH : k2Phi 9=(0:ℤ) := by decide
    have hC : k2Tcur 9=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_9 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_9 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 10=(-2:ℤ) := by decide
    have hH : k2Phi 10=(-1:ℤ) := by decide
    have hC : k2Tcur 10=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_10 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_10 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 11=(-8:ℤ) := by decide
    have hH : k2Phi 11=(-7:ℤ) := by decide
    have hC : k2Tcur 11=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_11 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_11 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 12=(-25:ℤ) := by decide
    have hH : k2Phi 12=(-24:ℤ) := by decide
    have hC : k2Tcur 12=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_12 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_12 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 13=(-72:ℤ) := by decide
    have hH : k2Phi 13=(-71:ℤ) := by decide
    have hC : k2Tcur 13=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_13 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_13 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 14=(-175:ℤ) := by decide
    have hH : k2Phi 14=(-174:ℤ) := by decide
    have hC : k2Tcur 14=3 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_14 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_14 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 15=(-378:ℤ) := by decide
    have hH : k2Phi 15=(-377:ℤ) := by decide
    have hC : k2Tcur 15=3 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_15 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_15 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 16=(-741:ℤ) := by decide
    have hH : k2Phi 16=(-740:ℤ) := by decide
    have hC : k2Tcur 16=6 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_16 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_16 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 17=(-1339:ℤ) := by decide
    have hH : k2Phi 17=(-1338:ℤ) := by decide
    have hC : k2Tcur 17=6 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_17 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_17 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 18=(-2260:ℤ) := by decide
    have hH : k2Phi 18=(-2259:ℤ) := by decide
    have hC : k2Tcur 18=11 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_18 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_18 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 19=(-3602:ℤ) := by decide
    have hH : k2Phi 19=(-3601:ℤ) := by decide
    have hC : k2Tcur 19=11 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_19 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_19 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
end EHReflect.Resolution.K497
