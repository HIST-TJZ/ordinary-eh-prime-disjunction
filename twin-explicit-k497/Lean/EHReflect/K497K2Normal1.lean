import EHReflect.K497K2Points1
import EHReflect.K497K2Cur1
import EHReflect.K497K2DataMatch
noncomputable section
namespace EHReflect.Resolution.K497
open Set ABudget
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem normalized_1 (i : ℕ) (hl : 20 ≤ i) (hu : i < 40) :
    ((k2Plo i:ℝ)/(k2S:ℝ)≤normalizedSlope (zMid i:ℝ) ∧
     normalizedSlope (zMid i:ℝ)≤(k2Phi i:ℝ)/(k2S:ℝ)) ∧
    (∀ x : ℝ, (i:ℝ)/200 ≤ x → x ≤ ((i:ℝ)+1)/200 → |turnPoly x| ≤ (k2Tcur i:ℝ)/10) := by
  interval_cases i
  · have hL : k2Plo 20=(-5469:ℤ) := by decide
    have hH : k2Phi 20=(-5467:ℤ) := by decide
    have hC : k2Tcur 20=19 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_20 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_20 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 21=(-7963:ℤ) := by decide
    have hH : k2Phi 21=(-7960:ℤ) := by decide
    have hC : k2Tcur 21=19 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_21 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_21 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 22=(-11185:ℤ) := by decide
    have hH : k2Phi 22=(-11183:ℤ) := by decide
    have hC : k2Tcur 22=27 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_22 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_22 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 23=(-15229:ℤ) := by decide
    have hH : k2Phi 23=(-15225:ℤ) := by decide
    have hC : k2Tcur 23=27 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_23 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_23 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 24=(-20178:ℤ) := by decide
    have hH : k2Phi 24=(-20172:ℤ) := by decide
    have hC : k2Tcur 24=37 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_24 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_24 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 25=(-26104:ℤ) := by decide
    have hH : k2Phi 25=(-26099:ℤ) := by decide
    have hC : k2Tcur 25=37 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_25 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_25 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 26=(-33063:ℤ) := by decide
    have hH : k2Phi 26=(-33057:ℤ) := by decide
    have hC : k2Tcur 26=48 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_26 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_26 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 27=(-41102:ℤ) := by decide
    have hH : k2Phi 27=(-41092:ℤ) := by decide
    have hC : k2Tcur 27=48 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_27 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_27 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 28=(-50251:ℤ) := by decide
    have hH : k2Phi 28=(-50245:ℤ) := by decide
    have hC : k2Tcur 28=59 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_28 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_28 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 29=(-60522:ℤ) := by decide
    have hH : k2Phi 29=(-60513:ℤ) := by decide
    have hC : k2Tcur 29=59 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_29 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_29 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 30=(-71923:ℤ) := by decide
    have hH : k2Phi 30=(-71910:ℤ) := by decide
    have hC : k2Tcur 30=69 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_30 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_30 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 31=(-84442:ℤ) := by decide
    have hH : k2Phi 31=(-84423:ℤ) := by decide
    have hC : k2Tcur 31=69 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_31 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_31 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 32=(-98066:ℤ) := by decide
    have hH : k2Phi 32=(-98056:ℤ) := by decide
    have hC : k2Tcur 32=78 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_32 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_32 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 33=(-112747:ℤ) := by decide
    have hH : k2Phi 33=(-112734:ℤ) := by decide
    have hC : k2Tcur 33=78 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_33 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_33 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 34=(-128460:ℤ) := by decide
    have hH : k2Phi 34=(-128442:ℤ) := by decide
    have hC : k2Tcur 34=87 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_34 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_34 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 35=(-145156:ℤ) := by decide
    have hH : k2Phi 35=(-145131:ℤ) := by decide
    have hC : k2Tcur 35=87 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_35 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_35 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 36=(-162780:ℤ) := by decide
    have hH : k2Phi 36=(-162748:ℤ) := by decide
    have hC : k2Tcur 36=94 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_36 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_36 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 37=(-181274:ℤ) := by decide
    have hH : k2Phi 37=(-181233:ℤ) := by decide
    have hC : k2Tcur 37=94 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_37 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_37 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 38=(-200587:ℤ) := by decide
    have hH : k2Phi 38=(-200567:ℤ) := by decide
    have hC : k2Tcur 38=101 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_38 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_38 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 39=(-220622:ℤ) := by decide
    have hH : k2Phi 39=(-220598:ℤ) := by decide
    have hC : k2Tcur 39=101 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_39 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_39 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
end EHReflect.Resolution.K497
