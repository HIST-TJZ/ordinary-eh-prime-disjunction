import EHReflect.K497TurnPoly
import EHReflect.ABudgetCurvatureBoxes
import EHReflect.RadiusSharpProfileJet
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem turnBox8 (x : ℝ) (hl : ((2:ℝ)/25)≤x) (hu : x≤((9:ℝ)/100)) :
    |turnPoly x|≤((3:ℝ)/5) ∧ |turnPoly (1-x)|≤((7:ℝ)/5) := by

  have hq0 := rawBox8 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (11:ℚ)/1000000 ≤ ((results pq8 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq8 []).getD (qidx 0) zeroBox).hi ≤ (9:ℚ)/200000 := by decide +kernel
  have hg0 : Holds ((11:ℝ)/1000000) ((9:ℝ)/200000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (11:ℝ)/1000000 ≤ (((results pq8 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox8 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1377:ℚ)/1000000 ≤ ((results pq8 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq8 []).getD (qidx 1) zeroBox).hi ≤ (7063:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1377:ℝ)/1000000) ((7063:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1377:ℝ)/1000000 ≤ (((results pq8 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox8 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (141301:ℚ)/1000000 ≤ ((results pq8 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq8 []).getD (qidx 2) zeroBox).hi ≤ (187407:ℚ)/200000 := by decide +kernel
  have hg2 : Holds ((141301:ℝ)/1000000) ((187407:ℝ)/200000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (141301:ℝ)/1000000 ≤ (((results pq8 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((29:ℝ)/50) ((59:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((4097729:ℝ)/50000000) ((11057013:ℝ)/20000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((141:ℝ)/100) ((71:ℝ)/50) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((19923441:ℝ)/100000000) ((13305897:ℝ)/10000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox9 (x : ℝ) (hl : ((9:ℝ)/100)≤x) (hu : x≤((1:ℝ)/10)) :
    |turnPoly x|≤((11:ℝ)/10) ∧ |turnPoly (1-x)|≤((5:ℝ)/2) := by

  have hq0 := rawBox9 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (11:ℚ)/250000 ≤ ((results pq9 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq9 []).getD (qidx 0) zeroBox).hi ≤ (69:ℚ)/500000 := by decide +kernel
  have hg0 : Holds ((11:ℝ)/250000) ((69:ℝ)/500000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (11:ℝ)/250000 ≤ (((results pq9 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox9 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (4537:ℚ)/1000000 ≤ ((results pq9 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq9 []).getD (qidx 1) zeroBox).hi ≤ (8599:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((4537:ℝ)/1000000) ((8599:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (4537:ℝ)/1000000 ≤ (((results pq9 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox9 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (369339:ℚ)/1000000 ≤ ((results pq9 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq9 []).getD (qidx 2) zeroBox).hi ≤ (883259:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((369339:ℝ)/1000000) ((883259:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (369339:ℝ)/1000000 ≤ (((results pq9 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((59:ℝ)/100) ((3:ℝ)/5) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((21791001:ℝ)/100000000) ((2649777:ℝ)/2500000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((7:ℝ)/5) ((141:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((2585373:ℝ)/5000000) ((124539519:ℝ)/50000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox10 (x : ℝ) (hl : ((1:ℝ)/10)≤x) (hu : x≤((11:ℝ)/100)) :
    |turnPoly x|≤((19:ℝ)/10) ∧ |turnPoly (1-x)|≤((4:ℝ)/1) := by

  have hq0 := rawBox10 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (137:ℚ)/1000000 ≤ ((results pq10 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq10 []).getD (qidx 0) zeroBox).hi ≤ (347:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((137:ℝ)/1000000) ((347:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (137:ℝ)/1000000 ≤ (((results pq10 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox10 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (11557:ℚ)/1000000 ≤ ((results pq10 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq10 []).getD (qidx 1) zeroBox).hi ≤ (4387:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((11557:ℝ)/1000000) ((4387:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (11557:ℝ)/1000000 ≤ (((results pq10 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox10 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (761323:ℚ)/1000000 ≤ ((results pq10 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq10 []).getD (qidx 2) zeroBox).hi ≤ (715393:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((761323:ℝ)/1000000) ((715393:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (761323:ℝ)/1000000 ≤ (((results pq10 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((3:ℝ)/5) ((61:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((2283969:ℝ)/5000000) ((43638973:ℝ)/25000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((139:ℝ)/100) ((7:ℝ)/5) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((105823897:ℝ)/100000000) ((5007751:ℝ)/1250000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox11 (x : ℝ) (hl : ((11:ℝ)/100)≤x) (hu : x≤((3:ℝ)/25)) :
    |turnPoly x|≤((27:ℝ)/10) ∧ |turnPoly (1-x)|≤((29:ℝ)/5) := by

  have hq0 := rawBox11 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (173:ℚ)/500000 ≤ ((results pq11 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq11 []).getD (qidx 0) zeroBox).hi ≤ (749:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((173:ℝ)/500000) ((749:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (173:ℝ)/500000 ≤ (((results pq11 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox11 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (12231:ℚ)/500000 ≤ ((results pq11 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq11 []).getD (qidx 1) zeroBox).hi ≤ (15707:ℚ)/250000 := by decide +kernel
  have hg1 : Holds ((12231:ℝ)/500000) ((15707:ℝ)/250000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (12231:ℝ)/500000 ≤ (((results pq11 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox11 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (662667:ℚ)/500000 ≤ ((results pq11 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq11 []).getD (qidx 2) zeroBox).hi ≤ (4149349:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((662667:ℝ)/500000) ((4149349:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (662667:ℝ)/500000 ≤ (((results pq11 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((61:ℝ)/100) ((31:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((40422687:ℝ)/50000000) ((128629819:ℝ)/50000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((69:ℝ)/50) ((139:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((45724023:ℝ)/25000000) ((576759511:ℝ)/100000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox12 (x : ℝ) (hl : ((3:ℝ)/25)≤x) (hu : x≤((13:ℝ)/100)) :
    |turnPoly x|≤((37:ℝ)/10) ∧ |turnPoly (1-x)|≤((38:ℝ)/5) := by

  have hq0 := rawBox12 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (747:ℚ)/1000000 ≤ ((results pq12 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq12 []).getD (qidx 0) zeroBox).hi ≤ (9:ℚ)/6250 := by decide +kernel
  have hg0 : Holds ((747:ℝ)/1000000) ((9:ℝ)/6250) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (747:ℝ)/1000000 ≤ (((results pq12 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox12 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (361:ℚ)/8000 ≤ ((results pq12 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq12 []).getD (qidx 1) zeroBox).hi ≤ (6363:ℚ)/62500 := by decide +kernel
  have hg1 : Holds ((361:ℝ)/8000) ((6363:ℝ)/62500) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (361:ℝ)/8000 ≤ (((results pq12 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox12 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (509433:ℚ)/250000 ≤ ((results pq12 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq12 []).getD (qidx 2) zeroBox).hi ≤ (5537721:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((509433:ℝ)/250000) ((5537721:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (509433:ℝ)/250000 ≤ (((results pq12 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((31:ℝ)/50) ((63:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((15792423:ℝ)/12500000) ((348876423:ℝ)/100000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((137:ℝ)/100) ((69:ℝ)/50) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((69792321:ℝ)/25000000) ((382102749:ℝ)/50000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox13 (x : ℝ) (hl : ((13:ℝ)/100)≤x) (hu : x≤((7:ℝ)/50)) :
    |turnPoly x|≤((24:ℝ)/5) ∧ |turnPoly (1-x)|≤((47:ℝ)/5) := by

  have hq0 := rawBox13 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (359:ℚ)/250000 ≤ ((results pq13 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq13 []).getD (qidx 0) zeroBox).hi ≤ (101:ℚ)/40000 := by decide +kernel
  have hg0 : Holds ((359:ℝ)/250000) ((101:ℝ)/40000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (359:ℝ)/250000 ≤ (((results pq13 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox13 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (937:ℚ)/12500 ≤ ((results pq13 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq13 []).getD (qidx 1) zeroBox).hi ≤ (76337:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((937:ℝ)/12500) ((76337:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (937:ℝ)/12500 ≤ (((results pq13 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox13 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (285253:ℚ)/100000 ≤ ((results pq13 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq13 []).getD (qidx 2) zeroBox).hi ≤ (6935179:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((285253:ℝ)/100000) ((6935179:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (285253:ℝ)/100000 ≤ (((results pq13 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((63:ℝ)/100) ((16:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((17970939:ℝ)/10000000) ((6935179:ℝ)/1562500) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((34:ℝ)/25) ((137:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((4849301:ℝ)/1250000) ((950119523:ℝ)/100000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox14 (x : ℝ) (hl : ((7:ℝ)/50)≤x) (hu : x≤((3:ℝ)/20)) :
    |turnPoly x|≤((59:ℝ)/10) ∧ |turnPoly (1-x)|≤((111:ℝ)/10) := by

  have hq0 := rawBox14 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (1259:ℚ)/500000 ≤ ((results pq14 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq14 []).getD (qidx 0) zeroBox).hi ≤ (4117:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((1259:ℝ)/500000) ((4117:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (1259:ℝ)/500000 ≤ (((results pq14 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox14 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (114753:ℚ)/1000000 ≤ ((results pq14 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq14 []).getD (qidx 1) zeroBox).hi ≤ (215319:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((114753:ℝ)/1000000) ((215319:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (114753:ℝ)/1000000 ≤ (((results pq14 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox14 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1856787:ℚ)/500000 ≤ ((results pq14 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq14 []).getD (qidx 2) zeroBox).hi ≤ (8263521:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((1856787:ℝ)/500000) ((8263521:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1856787:ℝ)/500000 ≤ (((results pq14 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((16:ℝ)/25) ((13:ℝ)/20) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((1856787:ℝ)/781250) ((107425773:ℝ)/20000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((27:ℝ)/20) ((34:ℝ)/25) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((50133249:ℝ)/10000000) ((140479857:ℝ)/12500000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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
