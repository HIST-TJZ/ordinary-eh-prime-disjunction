import EHReflect.K497K2Points6
import EHReflect.K497K2Cur6
import EHReflect.K497K2DataMatch
noncomputable section
namespace EHReflect.Resolution.K497
open Set ABudget
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem normalized_6 (i : ℕ) (hl : 120 ≤ i) (hu : i < 140) :
    ((k2Plo i:ℝ)/(k2S:ℝ)≤normalizedSlope (zMid i:ℝ) ∧
     normalizedSlope (zMid i:ℝ)≤(k2Phi i:ℝ)/(k2S:ℝ)) ∧
    (∀ x : ℝ, (i:ℝ)/200 ≤ x → x ≤ ((i:ℝ)+1)/200 → |turnPoly x| ≤ (k2Tcur i:ℝ)/10) := by
  interval_cases i
  · have hL : k2Plo 120=(-1466766:ℤ) := by decide
    have hH : k2Phi 120=(-1466706:ℤ) := by decide
    have hC : k2Tcur 120=30 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_120 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_120 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 121=(-1470038:ℤ) := by decide
    have hH : k2Phi 121=(-1469979:ℤ) := by decide
    have hC : k2Tcur 121=30 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_121 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_121 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 122=(-1472724:ℤ) := by decide
    have hH : k2Phi 122=(-1472666:ℤ) := by decide
    have hC : k2Tcur 122=26 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_122 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_122 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 123=(-1474794:ℤ) := by decide
    have hH : k2Phi 123=(-1474737:ℤ) := by decide
    have hC : k2Tcur 123=26 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_123 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_123 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 124=(-1476185:ℤ) := by decide
    have hH : k2Phi 124=(-1476035:ℤ) := by decide
    have hC : k2Tcur 124=22 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_124 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_124 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 125=(-1476907:ℤ) := by decide
    have hH : k2Phi 125=(-1476761:ℤ) := by decide
    have hC : k2Tcur 125=22 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_125 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_125 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 126=(-1476911:ℤ) := by decide
    have hH : k2Phi 126=(-1476768:ℤ) := by decide
    have hC : k2Tcur 126=24 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_126 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_126 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 127=(-1476161:ℤ) := by decide
    have hH : k2Phi 127=(-1476022:ℤ) := by decide
    have hC : k2Tcur 127=24 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_127 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_127 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 128=(-1474624:ℤ) := by decide
    have hH : k2Phi 128=(-1474489:ℤ) := by decide
    have hC : k2Tcur 128=31 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_128 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_128 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 129=(-1472264:ℤ) := by decide
    have hH : k2Phi 129=(-1472133:ℤ) := by decide
    have hC : k2Tcur 129=31 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_129 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_129 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 130=(-1469046:ℤ) := by decide
    have hH : k2Phi 130=(-1468921:ℤ) := by decide
    have hC : k2Tcur 130=38 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_130 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_130 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 131=(-1464937:ℤ) := by decide
    have hH : k2Phi 131=(-1464816:ℤ) := by decide
    have hC : k2Tcur 131=38 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_131 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_131 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 132=(-1459902:ℤ) := by decide
    have hH : k2Phi 132=(-1459786:ℤ) := by decide
    have hC : k2Tcur 132=47 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_132 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_132 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 133=(-1453909:ℤ) := by decide
    have hH : k2Phi 133=(-1453798:ℤ) := by decide
    have hC : k2Tcur 133=47 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_133 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_133 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 134=(-1446926:ℤ) := by decide
    have hH : k2Phi 134=(-1446820:ℤ) := by decide
    have hC : k2Tcur 134=56 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_134 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_134 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 135=(-1438923:ℤ) := by decide
    have hH : k2Phi 135=(-1438822:ℤ) := by decide
    have hC : k2Tcur 135=56 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_135 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_135 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 136=(-1429872:ℤ) := by decide
    have hH : k2Phi 136=(-1429777:ℤ) := by decide
    have hC : k2Tcur 136=65 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_136 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_136 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 137=(-1419748:ℤ) := by decide
    have hH : k2Phi 137=(-1419658:ℤ) := by decide
    have hC : k2Tcur 137=65 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_137 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_137 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 138=(-1408528:ℤ) := by decide
    have hH : k2Phi 138=(-1408443:ℤ) := by decide
    have hC : k2Tcur 138=75 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_138 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_138 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 139=(-1396193:ℤ) := by decide
    have hH : k2Phi 139=(-1396113:ℤ) := by decide
    have hC : k2Tcur 139=75 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_139 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_139 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
end EHReflect.Resolution.K497
