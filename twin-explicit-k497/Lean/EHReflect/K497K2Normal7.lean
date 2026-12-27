import EHReflect.K497K2Points7
import EHReflect.K497K2Cur7
import EHReflect.K497K2DataMatch
noncomputable section
namespace EHReflect.Resolution.K497
open Set ABudget
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem normalized_7 (i : ℕ) (hl : 140 ≤ i) (hu : i < 160) :
    ((k2Plo i:ℝ)/(k2S:ℝ)≤normalizedSlope (zMid i:ℝ) ∧
     normalizedSlope (zMid i:ℝ)≤(k2Phi i:ℝ)/(k2S:ℝ)) ∧
    (∀ x : ℝ, (i:ℝ)/200 ≤ x → x ≤ ((i:ℝ)+1)/200 → |turnPoly x| ≤ (k2Tcur i:ℝ)/10) := by
  interval_cases i
  · have hL : k2Plo 140=(-1382728:ℤ) := by decide
    have hH : k2Phi 140=(-1382654:ℤ) := by decide
    have hC : k2Tcur 140=85 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_140 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_140 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 141=(-1368077:ℤ) := by decide
    have hH : k2Phi 141=(-1367891:ℤ) := by decide
    have hC : k2Tcur 141=85 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_141 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_141 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 142=(-1352298:ℤ) := by decide
    have hH : k2Phi 142=(-1352125:ℤ) := by decide
    have hC : k2Tcur 142=95 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_142 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_142 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 143=(-1335363:ℤ) := by decide
    have hH : k2Phi 143=(-1335204:ℤ) := by decide
    have hC : k2Tcur 143=95 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_143 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_143 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 144=(-1317276:ℤ) := by decide
    have hH : k2Phi 144=(-1317129:ℤ) := by decide
    have hC : k2Tcur 144=105 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_144 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_144 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 145=(-1298046:ℤ) := by decide
    have hH : k2Phi 145=(-1297912:ℤ) := by decide
    have hC : k2Tcur 145=105 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_145 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_145 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 146=(-1277690:ℤ) := by decide
    have hH : k2Phi 146=(-1277568:ℤ) := by decide
    have hC : k2Tcur 146=115 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_146 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_146 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 147=(-1256233:ℤ) := by decide
    have hH : k2Phi 147=(-1256122:ℤ) := by decide
    have hC : k2Tcur 147=115 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_147 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_147 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 148=(-1233706:ℤ) := by decide
    have hH : k2Phi 148=(-1233606:ℤ) := by decide
    have hC : k2Tcur 148=124 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_148 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_148 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 149=(-1210150:ℤ) := by decide
    have hH : k2Phi 149=(-1210061:ℤ) := by decide
    have hC : k2Tcur 149=124 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_149 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_149 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 150=(-1185615:ℤ) := by decide
    have hH : k2Phi 150=(-1185536:ℤ) := by decide
    have hC : k2Tcur 150=133 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_150 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_150 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 151=(-1160161:ℤ) := by decide
    have hH : k2Phi 151=(-1160091:ℤ) := by decide
    have hC : k2Tcur 151=133 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_151 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_151 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 152=(-1133857:ℤ) := by decide
    have hH : k2Phi 152=(-1133796:ℤ) := by decide
    have hC : k2Tcur 152=141 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_152 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_152 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 153=(-1106785:ℤ) := by decide
    have hH : k2Phi 153=(-1106731:ℤ) := by decide
    have hC : k2Tcur 153=141 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_153 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_153 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 154=(-1078963:ℤ) := by decide
    have hH : k2Phi 154=(-1078838:ℤ) := by decide
    have hC : k2Tcur 154=147 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_154 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_154 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 155=(-1050588:ℤ) := by decide
    have hH : k2Phi 155=(-1050481:ℤ) := by decide
    have hC : k2Tcur 155=147 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_155 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_155 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 156=(-1021729:ℤ) := by decide
    have hH : k2Phi 156=(-1021637:ℤ) := by decide
    have hC : k2Tcur 156=151 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_156 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_156 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 157=(-992502:ℤ) := by decide
    have hH : k2Phi 157=(-992425:ℤ) := by decide
    have hC : k2Tcur 157=151 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_157 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_157 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 158=(-963034:ℤ) := by decide
    have hH : k2Phi 158=(-962969:ℤ) := by decide
    have hC : k2Tcur 158=154 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_158 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_158 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 159=(-933461:ℤ) := by decide
    have hH : k2Phi 159=(-933407:ℤ) := by decide
    have hC : k2Tcur 159=154 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_159 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_159 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
end EHReflect.Resolution.K497
