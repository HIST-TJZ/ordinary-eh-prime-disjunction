import EHReflect.K497TurnPoly
import EHReflect.ABudgetCurvatureBoxes
import EHReflect.RadiusSharpProfileJet
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem turnBox22 (x : ℝ) (hl : ((11:ℝ)/50)≤x) (hu : x≤((23:ℝ)/100)) :
    |turnPoly x|≤((56:ℝ)/5) ∧ |turnPoly (1-x)|≤((147:ℝ)/10) := by

  have hq0 := rawBox22 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (36553:ℚ)/1000000 ≤ ((results pq22 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq22 []).getD (qidx 0) zeroBox).hi ≤ (22813:ℚ)/500000 := by decide +kernel
  have hg0 : Holds ((36553:ℝ)/1000000) ((22813:ℝ)/500000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (36553:ℝ)/1000000 ≤ (((results pq22 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox22 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (356909:ℚ)/500000 ≤ ((results pq22 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq22 []).getD (qidx 1) zeroBox).hi ≤ (492849:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((356909:ℝ)/500000) ((492849:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (356909:ℝ)/500000 ≤ (((results pq22 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox22 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (3761211:ℚ)/500000 ≤ ((results pq22 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq22 []).getD (qidx 2) zeroBox).hi ≤ (1255799:ℚ)/100000 := by decide +kernel
  have hg2 : Holds ((3761211:ℝ)/500000) ((1255799:ℝ)/100000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (3761211:ℝ)/500000 ≤ (((results pq22 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((18:ℝ)/25) ((73:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((33850899:ℝ)/6250000) ((91673327:ℝ)/10000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((127:ℝ)/100) ((32:ℝ)/25) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((477673797:ℝ)/50000000) ((1255799:ℝ)/78125) ((3/2-x)*D 2 Real.smoothTransition x) :=
    Interval.mul htR hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · unfold turnPoly
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpL.1,hpL.2]
  · rw [turnPoly,transition_reflected 0 (1-x),transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
    norm_num
    rw [show 1-x+1/2=(3:ℝ)/2-x by ring]
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpR.1,hpR.2]

theorem turnBox23 (x : ℝ) (hl : ((23:ℝ)/100)≤x) (hu : x≤((6:ℝ)/25)) :
    |turnPoly x|≤((113:ℝ)/10) ∧ |turnPoly (1-x)|≤((141:ℝ)/10) := by

  have hq0 := rawBox23 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (11213:ℚ)/250000 ≤ ((results pq23 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq23 []).getD (qidx 0) zeroBox).hi ≤ (1723:ℚ)/31250 := by decide +kernel
  have hg0 : Holds ((11213:ℝ)/250000) ((1723:ℝ)/31250) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (11213:ℝ)/250000 ≤ (((results pq23 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox23 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (80347:ℚ)/100000 ≤ ((results pq23 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq23 []).getD (qidx 1) zeroBox).hi ≤ (136357:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((80347:ℝ)/100000) ((136357:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (80347:ℝ)/100000 ≤ (((results pq23 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox23 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (7422757:ℚ)/1000000 ≤ ((results pq23 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq23 []).getD (qidx 2) zeroBox).hi ≤ (615433:ℚ)/50000 := by decide +kernel
  have hg2 : Holds ((7422757:ℝ)/1000000) ((615433:ℝ)/50000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (7422757:ℝ)/1000000 ≤ (((results pq23 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((73:ℝ)/100) ((37:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((541861261:ℝ)/100000000) ((22771021:ℝ)/2500000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((63:ℝ)/50) ((127:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((467633691:ℝ)/50000000) ((78159991:ℝ)/5000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
    Interval.mul htR hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · unfold turnPoly
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpL.1,hpL.2]
  · rw [turnPoly,transition_reflected 0 (1-x),transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
    norm_num
    rw [show 1-x+1/2=(3:ℝ)/2-x by ring]
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpR.1,hpR.2]

theorem turnBox24 (x : ℝ) (hl : ((6:ℝ)/25)≤x) (hu : x≤((1:ℝ)/4)) :
    |turnPoly x|≤((57:ℝ)/5) ∧ |turnPoly (1-x)|≤((133:ℝ)/10) := by

  have hq0 := rawBox24 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (54099:ℚ)/1000000 ≤ ((results pq24 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq24 []).getD (qidx 0) zeroBox).hi ≤ (8203:ℚ)/125000 := by decide +kernel
  have hg0 : Holds ((54099:ℝ)/1000000) ((8203:ℝ)/125000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (54099:ℝ)/1000000 ≤ (((results pq24 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox24 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (891723:ℚ)/1000000 ≤ ((results pq24 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq24 []).getD (qidx 1) zeroBox).hi ≤ (1193109:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((891723:ℝ)/1000000) ((1193109:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (891723:ℝ)/1000000 ≤ (((results pq24 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox24 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (45127:ℚ)/6250 ≤ ((results pq24 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq24 []).getD (qidx 2) zeroBox).hi ≤ (14927:ℚ)/1250 := by decide +kernel
  have hg2 : Holds ((45127:ℝ)/6250) ((14927:ℝ)/1250) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (45127:ℝ)/6250 ≤ (((results pq24 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((37:ℝ)/50) ((3:ℝ)/4) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((1669699:ℝ)/312500) ((44781:ℝ)/5000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((5:ℝ)/4) ((63:ℝ)/50) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((45127:ℝ)/5000) ((940401:ℝ)/62500) ((3/2-x)*D 2 Real.smoothTransition x) :=
    Interval.mul htR hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · unfold turnPoly
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpL.1,hpL.2]
  · rw [turnPoly,transition_reflected 0 (1-x),transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
    norm_num
    rw [show 1-x+1/2=(3:ℝ)/2-x by ring]
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpR.1,hpR.2]

theorem turnBox25 (x : ℝ) (hl : ((1:ℝ)/4)≤x) (hu : x≤((13:ℝ)/50)) :
    |turnPoly x|≤((57:ℝ)/5) ∧ |turnPoly (1-x)|≤((62:ℝ)/5) := by

  have hq0 := rawBox25 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (32137:ℚ)/500000 ≤ ((results pq25 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq25 []).getD (qidx 0) zeroBox).hi ≤ (77061:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((32137:ℝ)/500000) ((77061:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (32137:ℝ)/500000 ≤ (((results pq25 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox25 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (122191:ℚ)/125000 ≤ ((results pq25 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq25 []).getD (qidx 1) zeroBox).hi ≤ (80717:ℚ)/62500 := by decide +kernel
  have hg1 : Holds ((122191:ℝ)/125000) ((80717:ℝ)/62500) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (122191:ℝ)/125000 ≤ (((results pq25 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox25 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (6932261:ℚ)/1000000 ≤ ((results pq25 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq25 []).getD (qidx 2) zeroBox).hi ≤ (2869747:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((6932261:ℝ)/1000000) ((2869747:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (6932261:ℝ)/1000000 ≤ (((results pq25 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((3:ℝ)/4) ((19:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((20796783:ℝ)/4000000) ((54525193:ℝ)/6250000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((31:ℝ)/25) ((5:ℝ)/4) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((214900091:ℝ)/25000000) ((2869747:ℝ)/200000) ((3/2-x)*D 2 Real.smoothTransition x) :=
    Interval.mul htR hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · unfold turnPoly
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpL.1,hpL.2]
  · rw [turnPoly,transition_reflected 0 (1-x),transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
    norm_num
    rw [show 1-x+1/2=(3:ℝ)/2-x by ring]
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpR.1,hpR.2]

theorem turnBox26 (x : ℝ) (hl : ((13:ℝ)/50)≤x) (hu : x≤((27:ℝ)/100)) :
    |turnPoly x|≤((56:ℝ)/5) ∧ |turnPoly (1-x)|≤((23:ℝ)/2) := by

  have hq0 := rawBox26 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (4709:ℚ)/62500 ≤ ((results pq26 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq26 []).getD (qidx 0) zeroBox).hi ≤ (1397:ℚ)/15625 := by decide +kernel
  have hg0 : Holds ((4709:ℝ)/62500) ((1397:ℝ)/15625) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (4709:ℝ)/62500 ≤ (((results pq26 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox26 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1060027:ℚ)/1000000 ≤ ((results pq26 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq26 []).getD (qidx 1) zeroBox).hi ≤ (1385163:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1060027:ℝ)/1000000) ((1385163:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1060027:ℝ)/1000000 ≤ (((results pq26 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox26 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (6575959:ℚ)/1000000 ≤ ((results pq26 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq26 []).getD (qidx 2) zeroBox).hi ≤ (10942181:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((6575959:ℝ)/1000000) ((10942181:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (6575959:ℝ)/1000000 ≤ (((results pq26 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((19:ℝ)/25) ((77:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((124943221:ℝ)/25000000) ((842547937:ℝ)/100000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((123:ℝ)/100) ((31:ℝ)/25) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((808842957:ℝ)/100000000) ((339207611:ℝ)/25000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
    Interval.mul htR hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · unfold turnPoly
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpL.1,hpL.2]
  · rw [turnPoly,transition_reflected 0 (1-x),transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
    norm_num
    rw [show 1-x+1/2=(3:ℝ)/2-x by ring]
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpR.1,hpR.2]

theorem turnBox27 (x : ℝ) (hl : ((27:ℝ)/100)≤x) (hu : x≤((7:ℝ)/25)) :
    |turnPoly x|≤((111:ℝ)/10) ∧ |turnPoly (1-x)|≤((21:ℝ)/2) := by

  have hq0 := rawBox27 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (21817:ℚ)/250000 ≤ ((results pq27 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq27 []).getD (qidx 0) zeroBox).hi ≤ (51309:ℚ)/500000 := by decide +kernel
  have hg0 : Holds ((21817:ℝ)/250000) ((51309:ℝ)/500000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (21817:ℝ)/250000 ≤ (((results pq27 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox27 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1138543:ℚ)/1000000 ≤ ((results pq27 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq27 []).getD (qidx 1) zeroBox).hi ≤ (184199:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((1138543:ℝ)/1000000) ((184199:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1138543:ℝ)/1000000 ≤ (((results pq27 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox27 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (6168199:ℚ)/1000000 ≤ ((results pq27 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq27 []).getD (qidx 2) zeroBox).hi ≤ (10351131:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((6168199:ℝ)/1000000) ((10351131:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (6168199:ℝ)/1000000 ≤ (((results pq27 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((77:ℝ)/100) ((39:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((474951323:ℝ)/100000000) ((403694109:ℝ)/50000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((61:ℝ)/50) ((123:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((376260139:ℝ)/50000000) ((1273189113:ℝ)/100000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
    Interval.mul htR hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · unfold turnPoly
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpL.1,hpL.2]
  · rw [turnPoly,transition_reflected 0 (1-x),transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
    norm_num
    rw [show 1-x+1/2=(3:ℝ)/2-x by ring]
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpR.1,hpR.2]

theorem turnBox28 (x : ℝ) (hl : ((7:ℝ)/25)≤x) (hu : x≤((29:ℝ)/100)) :
    |turnPoly x|≤((54:ℝ)/5) ∧ |turnPoly (1-x)|≤((19:ℝ)/2) := by

  have hq0 := rawBox28 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (100001:ℚ)/1000000 ≤ ((results pq28 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq28 []).getD (qidx 0) zeroBox).hi ≤ (729:ℚ)/6250 := by decide +kernel
  have hg0 : Holds ((100001:ℝ)/1000000) ((729:ℝ)/6250) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (100001:ℝ)/1000000 ≤ (((results pq28 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox28 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (37893:ℚ)/31250 ≤ ((results pq28 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq28 []).getD (qidx 1) zeroBox).hi ≤ (31127:ℚ)/20000 := by decide +kernel
  have hg1 : Holds ((37893:ℝ)/31250) ((31127:ℝ)/20000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (37893:ℝ)/31250 ≤ (((results pq28 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox28 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (5724573:ℚ)/1000000 ≤ ((results pq28 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq28 []).getD (qidx 2) zeroBox).hi ≤ (2430993:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((5724573:ℝ)/1000000) ((2430993:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (5724573:ℝ)/1000000 ≤ (((results pq28 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((39:ℝ)/50) ((79:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((223258347:ℝ)/50000000) ((192048447:ℝ)/25000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((121:ℝ)/100) ((61:ℝ)/50) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((692673333:ℝ)/100000000) ((148290573:ℝ)/12500000) ((3/2-x)*D 2 Real.smoothTransition x) :=
    Interval.mul htR hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · unfold turnPoly
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpL.1,hpL.2]
  · rw [turnPoly,transition_reflected 0 (1-x),transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
    norm_num
    rw [show 1-x+1/2=(3:ℝ)/2-x by ring]
    apply abs_le.mpr
    constructor <;> linarith only [hg1.1,hg1.2,hpR.1,hpR.2]

end EHReflect.Resolution.ABudget
