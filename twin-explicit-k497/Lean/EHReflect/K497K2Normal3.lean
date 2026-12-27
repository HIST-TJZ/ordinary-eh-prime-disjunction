import EHReflect.K497K2Points3
import EHReflect.K497K2Cur3
import EHReflect.K497K2DataMatch
noncomputable section
namespace EHReflect.Resolution.K497
open Set ABudget
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem normalized_3 (i : ℕ) (hl : 60 ≤ i) (hu : i < 80) :
    ((k2Plo i:ℝ)/(k2S:ℝ)≤normalizedSlope (zMid i:ℝ) ∧
     normalizedSlope (zMid i:ℝ)≤(k2Phi i:ℝ)/(k2S:ℝ)) ∧
    (∀ x : ℝ, (i:ℝ)/200 ≤ x → x ≤ ((i:ℝ)+1)/200 → |turnPoly x| ≤ (k2Tcur i:ℝ)/10) := by
  interval_cases i
  · have hL : k2Plo 60=(-701025:ℤ) := by decide
    have hH : k2Phi 60=(-700970:ℤ) := by decide
    have hC : k2Tcur 60=103 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_60 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_60 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 61=(-722638:ℤ) := by decide
    have hH : k2Phi 61=(-722578:ℤ) := by decide
    have hC : k2Tcur 61=103 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_61 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_61 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 62=(-743914:ℤ) := by decide
    have hH : k2Phi 62=(-743849:ℤ) := by decide
    have hC : k2Tcur 62=100 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_62 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_62 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 63=(-764841:ℤ) := by decide
    have hH : k2Phi 63=(-764773:ℤ) := by decide
    have hC : k2Tcur 63=100 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_63 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_63 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 64=(-785412:ℤ) := by decide
    have hH : k2Phi 64=(-785339:ℤ) := by decide
    have hC : k2Tcur 64=96 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_64 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_64 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 65=(-805619:ℤ) := by decide
    have hH : k2Phi 65=(-805541:ℤ) := by decide
    have hC : k2Tcur 65=96 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_65 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_65 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 66=(-825459:ℤ) := by decide
    have hH : k2Phi 66=(-825376:ℤ) := by decide
    have hC : k2Tcur 66=93 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_66 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_66 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 67=(-844928:ℤ) := by decide
    have hH : k2Phi 67=(-844841:ℤ) := by decide
    have hC : k2Tcur 67=93 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_67 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_67 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 68=(-864027:ℤ) := by decide
    have hH : k2Phi 68=(-863935:ℤ) := by decide
    have hC : k2Tcur 68=90 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_68 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_68 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 69=(-882756:ℤ) := by decide
    have hH : k2Phi 69=(-882659:ℤ) := by decide
    have hC : k2Tcur 69=90 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_69 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_69 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 70=(-901119:ℤ) := by decide
    have hH : k2Phi 70=(-901018:ℤ) := by decide
    have hC : k2Tcur 70=86 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_70 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_70 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 71=(-919119:ℤ) := by decide
    have hH : k2Phi 71=(-919013:ℤ) := by decide
    have hC : k2Tcur 71=86 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_71 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_71 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 72=(-936760:ℤ) := by decide
    have hH : k2Phi 72=(-936650:ℤ) := by decide
    have hC : k2Tcur 72=83 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_72 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_72 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 73=(-954050:ℤ) := by decide
    have hH : k2Phi 73=(-953936:ℤ) := by decide
    have hC : k2Tcur 73=83 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_73 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_73 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 74=(-970995:ℤ) := by decide
    have hH : k2Phi 74=(-970876:ℤ) := by decide
    have hC : k2Tcur 74=80 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_74 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_74 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 75=(-987601:ℤ) := by decide
    have hH : k2Phi 75=(-987478:ℤ) := by decide
    have hC : k2Tcur 75=80 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_75 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_75 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 76=(-1003918:ℤ) := by decide
    have hH : k2Phi 76=(-1003871:ℤ) := by decide
    have hC : k2Tcur 76=77 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_76 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_76 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 77=(-1019862:ℤ) := by decide
    have hH : k2Phi 77=(-1019813:ℤ) := by decide
    have hC : k2Tcur 77=77 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_77 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_77 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 78=(-1035495:ℤ) := by decide
    have hH : k2Phi 78=(-1035445:ℤ) := by decide
    have hC : k2Tcur 78=74 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_78 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_78 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
  · have hL : k2Plo 79=(-1050827:ℤ) := by decide
    have hH : k2Phi 79=(-1050776:ℤ) := by decide
    have hC : k2Tcur 79=74 := by decide
    rw [hL,hH,hC]
    norm_num only [k2S,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Nat.cast_pow]
    constructor
    · convert slope_79 using 1 <;> norm_num
    · intro x hl hu
      exact (cur_79 x (by linarith only [hl]) (by linarith only [hu])).trans (by norm_num)
end EHReflect.Resolution.K497
