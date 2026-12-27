import EHReflect.K497K2Points9
import EHReflect.K497K2Cur9
import EHReflect.K497K2DataMatch
noncomputable section
namespace EHReflect.Resolution.K497
open Set ABudget
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem normalized_9 (i : ℕ) (hl : 180 ≤ i) (hu : i < 200) :
    ((k2Plo i:ℝ)/(k2S:ℝ)≤normalizedSlope (zMid i:ℝ) ∧
     normalizedSlope (zMid i:ℝ)≤(k2Phi i:ℝ)/(k2S:ℝ)) ∧
    (∀ x : ℝ, (i:ℝ)/200 ≤ x → x ≤ ((i:ℝ)+1)/200 → |turnPoly x| ≤ (k2Tcur i:ℝ)/10) := by
  interval_cases i
  · have hL : k2Plo 180=(-532557:ℤ) := by decide
    have hH : k2Phi 180=(-532554:ℤ) := by decide
    have hC : k2Tcur 180=25 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_180 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_180 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 181=(-529549:ℤ) := by decide
    have hH : k2Phi 181=(-529548:ℤ) := by decide
    have hC : k2Tcur 181=25 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_181 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_181 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 182=(-527449:ℤ) := by decide
    have hH : k2Phi 182=(-527447:ℤ) := by decide
    have hC : k2Tcur 182=14 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_182 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_182 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 183=(-526062:ℤ) := by decide
    have hH : k2Phi 183=(-526060:ℤ) := by decide
    have hC : k2Tcur 183=14 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_183 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_183 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 184=(-525205:ℤ) := by decide
    have hH : k2Phi 184=(-525204:ℤ) := by decide
    have hC : k2Tcur 184=6 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_184 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_184 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 185=(-524718:ℤ) := by decide
    have hH : k2Phi 185=(-524716:ℤ) := by decide
    have hC : k2Tcur 185=6 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_185 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_185 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 186=(-524466:ℤ) := by decide
    have hH : k2Phi 186=(-524465:ℤ) := by decide
    have hC : k2Tcur 186=2 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_186 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_186 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 187=(-524352:ℤ) := by decide
    have hH : k2Phi 187=(-524351:ℤ) := by decide
    have hC : k2Tcur 187=2 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_187 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_187 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 188=(-524307:ℤ) := by decide
    have hH : k2Phi 188=(-524306:ℤ) := by decide
    have hC : k2Tcur 188=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_188 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_188 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 189=(-524293:ℤ) := by decide
    have hH : k2Phi 189=(-524292:ℤ) := by decide
    have hC : k2Tcur 189=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_189 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_189 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 190=(-524289:ℤ) := by decide
    have hH : k2Phi 190=(-524288:ℤ) := by decide
    have hC : k2Tcur 190=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_190 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_190 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 191=(-524289:ℤ) := by decide
    have hH : k2Phi 191=(-524288:ℤ) := by decide
    have hC : k2Tcur 191=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_191 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_191 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 192=(-524289:ℤ) := by decide
    have hH : k2Phi 192=(-524288:ℤ) := by decide
    have hC : k2Tcur 192=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_192 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_192 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 193=(-524289:ℤ) := by decide
    have hH : k2Phi 193=(-524288:ℤ) := by decide
    have hC : k2Tcur 193=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_193 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_193 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 194=(-524289:ℤ) := by decide
    have hH : k2Phi 194=(-524288:ℤ) := by decide
    have hC : k2Tcur 194=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_194 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_194 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 195=(-524289:ℤ) := by decide
    have hH : k2Phi 195=(-524288:ℤ) := by decide
    have hC : k2Tcur 195=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_195 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_195 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 196=(-524289:ℤ) := by decide
    have hH : k2Phi 196=(-524288:ℤ) := by decide
    have hC : k2Tcur 196=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_196 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_196 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 197=(-524289:ℤ) := by decide
    have hH : k2Phi 197=(-524288:ℤ) := by decide
    have hC : k2Tcur 197=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_197 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_197 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 198=(-524289:ℤ) := by decide
    have hH : k2Phi 198=(-524288:ℤ) := by decide
    have hC : k2Tcur 198=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_198 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_198 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 199=(-524289:ℤ) := by decide
    have hH : k2Phi 199=(-524288:ℤ) := by decide
    have hC : k2Tcur 199=1 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_199 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_199 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
end EHReflect.Resolution.K497
