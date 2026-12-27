import EHReflect.K497K2Points4
import EHReflect.K497K2Cur4
import EHReflect.K497K2DataMatch
noncomputable section
namespace EHReflect.Resolution.K497
open Set ABudget
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem normalized_4 (i : ℕ) (hl : 80 ≤ i) (hu : i < 100) :
    ((k2Plo i:ℝ)/(k2S:ℝ)≤normalizedSlope (zMid i:ℝ) ∧
     normalizedSlope (zMid i:ℝ)≤(k2Phi i:ℝ)/(k2S:ℝ)) ∧
    (∀ x : ℝ, (i:ℝ)/200 ≤ x → x ≤ ((i:ℝ)+1)/200 → |turnPoly x| ≤ (k2Tcur i:ℝ)/10) := by
  interval_cases i
  · have hL : k2Plo 80=(-1065864:ℤ) := by decide
    have hH : k2Phi 80=(-1065812:ℤ) := by decide
    have hC : k2Tcur 80=72 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_80 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_80 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 81=(-1080617:ℤ) := by decide
    have hH : k2Phi 81=(-1080564:ℤ) := by decide
    have hC : k2Tcur 81=72 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_81 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_81 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 82=(-1095093:ℤ) := by decide
    have hH : k2Phi 82=(-1095039:ℤ) := by decide
    have hC : k2Tcur 82=69 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_82 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_82 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 83=(-1109300:ℤ) := by decide
    have hH : k2Phi 83=(-1109246:ℤ) := by decide
    have hC : k2Tcur 83=69 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_83 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_83 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 84=(-1123248:ℤ) := by decide
    have hH : k2Phi 84=(-1123193:ℤ) := by decide
    have hC : k2Tcur 84=67 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_84 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_84 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 85=(-1136944:ℤ) := by decide
    have hH : k2Phi 85=(-1136889:ℤ) := by decide
    have hC : k2Tcur 85=67 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_85 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_85 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 86=(-1150396:ℤ) := by decide
    have hH : k2Phi 86=(-1150340:ℤ) := by decide
    have hC : k2Tcur 86=65 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_86 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_86 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 87=(-1163610:ℤ) := by decide
    have hH : k2Phi 87=(-1163555:ℤ) := by decide
    have hC : k2Tcur 87=65 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_87 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_87 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 88=(-1176594:ℤ) := by decide
    have hH : k2Phi 88=(-1176539:ℤ) := by decide
    have hC : k2Tcur 88=63 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_88 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_88 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 89=(-1189353:ℤ) := by decide
    have hH : k2Phi 89=(-1189298:ℤ) := by decide
    have hC : k2Tcur 89=63 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_89 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_89 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 90=(-1201894:ℤ) := by decide
    have hH : k2Phi 90=(-1201839:ℤ) := by decide
    have hC : k2Tcur 90=61 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_90 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_90 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 91=(-1214220:ℤ) := by decide
    have hH : k2Phi 91=(-1214167:ℤ) := by decide
    have hC : k2Tcur 91=61 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_91 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_91 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 92=(-1226337:ℤ) := by decide
    have hH : k2Phi 92=(-1226284:ℤ) := by decide
    have hC : k2Tcur 92=60 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_92 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_92 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 93=(-1238247:ℤ) := by decide
    have hH : k2Phi 93=(-1238196:ℤ) := by decide
    have hC : k2Tcur 93=60 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_93 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_93 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 94=(-1249953:ℤ) := by decide
    have hH : k2Phi 94=(-1249904:ℤ) := by decide
    have hC : k2Tcur 94=58 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_94 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_94 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 95=(-1261457:ℤ) := by decide
    have hH : k2Phi 95=(-1261409:ℤ) := by decide
    have hC : k2Tcur 95=58 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_95 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_95 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 96=(-1272759:ℤ) := by decide
    have hH : k2Phi 96=(-1272714:ℤ) := by decide
    have hC : k2Tcur 96=56 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_96 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_96 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 97=(-1283860:ℤ) := by decide
    have hH : k2Phi 97=(-1283818:ℤ) := by decide
    have hC : k2Tcur 97=56 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_97 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_97 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 98=(-1294758:ℤ) := by decide
    have hH : k2Phi 98=(-1294719:ℤ) := by decide
    have hC : k2Tcur 98=54 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_98 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_98 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 99=(-1305451:ℤ) := by decide
    have hH : k2Phi 99=(-1305416:ℤ) := by decide
    have hC : k2Tcur 99=54 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_99 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_99 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
end EHReflect.Resolution.K497
