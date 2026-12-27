import EHReflect.K497K2Points8
import EHReflect.K497K2Cur8
import EHReflect.K497K2DataMatch
noncomputable section
namespace EHReflect.Resolution.K497
open Set ABudget
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem normalized_8 (i : ℕ) (hl : 160 ≤ i) (hu : i < 180) :
    ((k2Plo i:ℝ)/(k2S:ℝ)≤normalizedSlope (zMid i:ℝ) ∧
     normalizedSlope (zMid i:ℝ)≤(k2Phi i:ℝ)/(k2S:ℝ)) ∧
    (∀ x : ℝ, (i:ℝ)/200 ≤ x → x ≤ ((i:ℝ)+1)/200 → |turnPoly x| ≤ (k2Tcur i:ℝ)/10) := by
  interval_cases i
  · have hL : k2Plo 160=(-903927:ℤ) := by decide
    have hH : k2Phi 160=(-903884:ℤ) := by decide
    have hC : k2Tcur 160=154 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_160 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_160 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 161=(-874587:ℤ) := by decide
    have hH : k2Phi 161=(-874552:ℤ) := by decide
    have hC : k2Tcur 161=154 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_161 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_161 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 162=(-845555:ℤ) := by decide
    have hH : k2Phi 162=(-845481:ℤ) := by decide
    have hC : k2Tcur 162=151 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_162 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_162 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 163=(-817044:ℤ) := by decide
    have hH : k2Phi 163=(-816986:ℤ) := by decide
    have hC : k2Tcur 163=151 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_163 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_163 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 164=(-789196:ℤ) := by decide
    have hH : k2Phi 164=(-789151:ℤ) := by decide
    have hC : k2Tcur 164=145 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_164 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_164 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 165=(-762173:ℤ) := by decide
    have hH : k2Phi 165=(-762138:ℤ) := by decide
    have hC : k2Tcur 165=145 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_165 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_165 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 166=(-736137:ℤ) := by decide
    have hH : k2Phi 166=(-736111:ℤ) := by decide
    have hC : k2Tcur 166=137 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_166 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_166 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 167=(-711245:ℤ) := by decide
    have hH : k2Phi 167=(-711226:ℤ) := by decide
    have hC : k2Tcur 167=137 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_167 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_167 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 168=(-687620:ℤ) := by decide
    have hH : k2Phi 168=(-687584:ℤ) := by decide
    have hC : k2Tcur 168=125 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_168 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_168 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 169=(-665428:ℤ) := by decide
    have hH : k2Phi 169=(-665402:ℤ) := by decide
    have hC : k2Tcur 169=125 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_169 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_169 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 170=(-644780:ℤ) := by decide
    have hH : k2Phi 170=(-644762:ℤ) := by decide
    have hC : k2Tcur 170=111 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_170 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_170 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 171=(-625780:ℤ) := by decide
    have hH : k2Phi 171=(-625768:ℤ) := by decide
    have hC : k2Tcur 171=111 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_171 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_171 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 172=(-608501:ℤ) := by decide
    have hH : k2Phi 172=(-608481:ℤ) := by decide
    have hC : k2Tcur 172=94 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_172 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_172 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 173=(-593007:ℤ) := by decide
    have hH : k2Phi 173=(-592994:ℤ) := by decide
    have hC : k2Tcur 173=94 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_173 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_173 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 174=(-579322:ℤ) := by decide
    have hH : k2Phi 174=(-579314:ℤ) := by decide
    have hC : k2Tcur 174=76 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_174 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_174 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 175=(-567440:ℤ) := by decide
    have hH : k2Phi 175=(-567428:ℤ) := by decide
    have hC : k2Tcur 175=76 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_175 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_175 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 176=(-557322:ℤ) := by decide
    have hH : k2Phi 176=(-557316:ℤ) := by decide
    have hC : k2Tcur 176=58 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_176 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_176 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 177=(-548897:ℤ) := by decide
    have hH : k2Phi 177=(-548893:ℤ) := by decide
    have hC : k2Tcur 177=58 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_177 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_177 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 178=(-542057:ℤ) := by decide
    have hH : k2Phi 178=(-542052:ℤ) := by decide
    have hC : k2Tcur 178=40 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_178 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_178 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 179=(-536665:ℤ) := by decide
    have hH : k2Phi 179=(-536662:ℤ) := by decide
    have hC : k2Tcur 179=40 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_179 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_179 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
end EHReflect.Resolution.K497
