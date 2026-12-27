import EHReflect.K497K2Points2
import EHReflect.K497K2Cur2
import EHReflect.K497K2DataMatch
noncomputable section
namespace EHReflect.Resolution.K497
open Set ABudget
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem normalized_2 (i : ℕ) (hl : 40 ≤ i) (hu : i < 60) :
    ((k2Plo i:ℝ)/(k2S:ℝ)≤normalizedSlope (zMid i:ℝ) ∧
     normalizedSlope (zMid i:ℝ)≤(k2Phi i:ℝ)/(k2S:ℝ)) ∧
    (∀ x : ℝ, (i:ℝ)/200 ≤ x → x ≤ ((i:ℝ)+1)/200 → |turnPoly x| ≤ (k2Tcur i:ℝ)/10) := by
  interval_cases i
  · have hL : k2Plo 40=(-241334:ℤ) := by decide
    have hH : k2Phi 40=(-241304:ℤ) := by decide
    have hC : k2Tcur 40=106 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_40 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_40 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 41=(-262653:ℤ) := by decide
    have hH : k2Phi 41=(-262617:ℤ) := by decide
    have hC : k2Tcur 41=106 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_41 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_41 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 42=(-284508:ℤ) := by decide
    have hH : k2Phi 42=(-284463:ℤ) := by decide
    have hC : k2Tcur 42=109 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_42 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_42 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 43=(-306828:ℤ) := by decide
    have hH : k2Phi 43=(-306775:ℤ) := by decide
    have hC : k2Tcur 43=109 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_43 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_43 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 44=(-329546:ℤ) := by decide
    have hH : k2Phi 44=(-329483:ℤ) := by decide
    have hC : k2Tcur 44=112 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_44 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_44 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 45=(-352594:ℤ) := by decide
    have hH : k2Phi 45=(-352520:ℤ) := by decide
    have hC : k2Tcur 45=112 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_45 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_45 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 46=(-375936:ℤ) := by decide
    have hH : k2Phi 46=(-375904:ℤ) := by decide
    have hC : k2Tcur 46=113 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_46 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_46 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 47=(-399441:ℤ) := by decide
    have hH : k2Phi 47=(-399403:ℤ) := by decide
    have hC : k2Tcur 47=113 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_47 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_47 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 48=(-423094:ℤ) := by decide
    have hH : k2Phi 48=(-423051:ℤ) := by decide
    have hC : k2Tcur 48=114 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_48 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_48 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 49=(-446838:ℤ) := by decide
    have hH : k2Phi 49=(-446789:ℤ) := by decide
    have hC : k2Tcur 49=114 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_49 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_49 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 50=(-470617:ℤ) := by decide
    have hH : k2Phi 50=(-470561:ℤ) := by decide
    have hC : k2Tcur 50=114 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_50 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_50 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 51=(-494381:ℤ) := by decide
    have hH : k2Phi 51=(-494317:ℤ) := by decide
    have hC : k2Tcur 51=114 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_51 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_51 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 52=(-518082:ℤ) := by decide
    have hH : k2Phi 52=(-518011:ℤ) := by decide
    have hC : k2Tcur 52=112 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_52 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_52 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 53=(-541677:ℤ) := by decide
    have hH : k2Phi 53=(-541598:ℤ) := by decide
    have hC : k2Tcur 53=112 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_53 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_53 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 54=(-565127:ℤ) := by decide
    have hH : k2Phi 54=(-565039:ℤ) := by decide
    have hC : k2Tcur 54=111 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_54 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_54 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 55=(-588395:ℤ) := by decide
    have hH : k2Phi 55=(-588298:ℤ) := by decide
    have hC : k2Tcur 55=111 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_55 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_55 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 56=(-611450:ℤ) := by decide
    have hH : k2Phi 56=(-611344:ℤ) := by decide
    have hC : k2Tcur 56=108 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_56 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_56 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 57=(-634263:ℤ) := by decide
    have hH : k2Phi 57=(-634146:ℤ) := by decide
    have hC : k2Tcur 57=108 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_57 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_57 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 58=(-656807:ℤ) := by decide
    have hH : k2Phi 58=(-656680:ℤ) := by decide
    have hC : k2Tcur 58=106 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_58 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_58 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 59=(-679091:ℤ) := by decide
    have hH : k2Phi 59=(-679039:ℤ) := by decide
    have hC : k2Tcur 59=106 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_59 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_59 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
end EHReflect.Resolution.K497
