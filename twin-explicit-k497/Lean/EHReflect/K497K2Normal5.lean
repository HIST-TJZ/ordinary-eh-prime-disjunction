import EHReflect.K497K2Points5
import EHReflect.K497K2Cur5
import EHReflect.K497K2DataMatch
noncomputable section
namespace EHReflect.Resolution.K497
open Set ABudget
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem normalized_5 (i : ℕ) (hl : 100 ≤ i) (hu : i < 120) :
    ((k2Plo i:ℝ)/(k2S:ℝ)≤normalizedSlope (zMid i:ℝ) ∧
     normalizedSlope (zMid i:ℝ)≤(k2Phi i:ℝ)/(k2S:ℝ)) ∧
    (∀ x : ℝ, (i:ℝ)/200 ≤ x → x ≤ ((i:ℝ)+1)/200 → |turnPoly x| ≤ (k2Tcur i:ℝ)/10) := by
  interval_cases i
  · have hL : k2Plo 100=(-1315969:ℤ) := by decide
    have hH : k2Phi 100=(-1315933:ℤ) := by decide
    have hC : k2Tcur 100=53 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_100 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_100 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 101=(-1326241:ℤ) := by decide
    have hH : k2Phi 101=(-1326202:ℤ) := by decide
    have hC : k2Tcur 101=53 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_101 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_101 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 102=(-1336296:ℤ) := by decide
    have hH : k2Phi 102=(-1336254:ℤ) := by decide
    have hC : k2Tcur 102=51 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_102 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_102 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 103=(-1346128:ℤ) := by decide
    have hH : k2Phi 103=(-1346082:ℤ) := by decide
    have hC : k2Tcur 103=51 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_103 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_103 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 104=(-1355727:ℤ) := by decide
    have hH : k2Phi 104=(-1355679:ℤ) := by decide
    have hC : k2Tcur 104=50 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_104 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_104 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 105=(-1365087:ℤ) := by decide
    have hH : k2Phi 105=(-1365036:ℤ) := by decide
    have hC : k2Tcur 105=50 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_105 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_105 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 106=(-1374196:ℤ) := by decide
    have hH : k2Phi 106=(-1374144:ℤ) := by decide
    have hC : k2Tcur 106=48 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_106 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_106 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 107=(-1383044:ℤ) := by decide
    have hH : k2Phi 107=(-1382990:ℤ) := by decide
    have hC : k2Tcur 107=48 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_107 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_107 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 108=(-1391618:ℤ) := by decide
    have hH : k2Phi 108=(-1391562:ℤ) := by decide
    have hC : k2Tcur 108=46 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_108 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_108 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 109=(-1399904:ℤ) := by decide
    have hH : k2Phi 109=(-1399846:ℤ) := by decide
    have hC : k2Tcur 109=46 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_109 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_109 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 110=(-1407887:ℤ) := by decide
    have hH : k2Phi 110=(-1407828:ℤ) := by decide
    have hC : k2Tcur 110=44 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_110 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_110 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 111=(-1415550:ℤ) := by decide
    have hH : k2Phi 111=(-1415491:ℤ) := by decide
    have hC : k2Tcur 111=44 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_111 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_111 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 112=(-1422876:ℤ) := by decide
    have hH : k2Phi 112=(-1422816:ℤ) := by decide
    have hC : k2Tcur 112=42 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_112 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_112 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 113=(-1429846:ℤ) := by decide
    have hH : k2Phi 113=(-1429785:ℤ) := by decide
    have hC : k2Tcur 113=42 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_113 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_113 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 114=(-1436438:ℤ) := by decide
    have hH : k2Phi 114=(-1436377:ℤ) := by decide
    have hC : k2Tcur 114=40 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_114 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_114 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 115=(-1442632:ℤ) := by decide
    have hH : k2Phi 115=(-1442571:ℤ) := by decide
    have hC : k2Tcur 115=40 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_115 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_115 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 116=(-1448404:ℤ) := by decide
    have hH : k2Phi 116=(-1448342:ℤ) := by decide
    have hC : k2Tcur 116=37 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_116 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_116 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 117=(-1453729:ℤ) := by decide
    have hH : k2Phi 117=(-1453668:ℤ) := by decide
    have hC : k2Tcur 117=37 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_117 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_117 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 118=(-1458583:ℤ) := by decide
    have hH : k2Phi 118=(-1458522:ℤ) := by decide
    have hC : k2Tcur 118=34 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_118 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_118 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 119=(-1462938:ℤ) := by decide
    have hH : k2Phi 119=(-1462877:ℤ) := by decide
    have hC : k2Tcur 119=34 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_119 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_119 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
end EHReflect.Resolution.K497
