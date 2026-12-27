import EHReflect.K497TurnPoly
import EHReflect.ABudgetCurvatureBoxes
import EHReflect.RadiusSharpProfileJet
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem turnBox15 (x : ℝ) (hl : ((3:ℝ)/20)≤x) (hu : x≤((4:ℝ)/25)) :
    |turnPoly x|≤((69:ℝ)/10) ∧ |turnPoly (1-x)|≤((25:ℝ)/2) := by

  have hq0 := rawBox15 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (4101:ℚ)/1000000 ≤ ((results pq15 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq15 []).getD (qidx 0) zeroBox).hi ≤ (6323:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((4101:ℝ)/1000000) ((6323:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (4101:ℝ)/1000000 ≤ (((results pq15 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox15 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (82319:ℚ)/500000 ≤ ((results pq15 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq15 []).getD (qidx 1) zeroBox).hi ≤ (289003:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((82319:ℝ)/500000) ((289003:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (82319:ℝ)/500000 ≤ (((results pq15 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox15 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (4564907:ℚ)/1000000 ≤ ((results pq15 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq15 []).getD (qidx 2) zeroBox).hi ≤ (2365719:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((4564907:ℝ)/1000000) ((2365719:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (4564907:ℝ)/1000000 ≤ (((results pq15 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((13:ℝ)/20) ((33:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((59343791:ℝ)/20000000) ((78068727:ℝ)/12500000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((67:ℝ)/50) ((27:ℝ)/20) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((305848769:ℝ)/50000000) ((63874413:ℝ)/5000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox16 (x : ℝ) (hl : ((4:ℝ)/25)≤x) (hu : x≤((17:ℝ)/100)) :
    |turnPoly x|≤((39:ℝ)/5) ∧ |turnPoly (1-x)|≤((137:ℝ)/10) := by

  have hq0 := rawBox16 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (629:ℚ)/100000 ≤ ((results pq16 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq16 []).getD (qidx 0) zeroBox).hi ≤ (9243:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((629:ℝ)/100000) ((9243:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (629:ℝ)/100000 ≤ (((results pq16 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox16 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (112077:ℚ)/500000 ≤ ((results pq16 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq16 []).getD (qidx 1) zeroBox).hi ≤ (93127:ℚ)/250000 := by decide +kernel
  have hg1 : Holds ((112077:ℝ)/500000) ((93127:ℝ)/250000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (112077:ℝ)/500000 ≤ (((results pq16 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox16 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (2678837:ℚ)/500000 ≤ ((results pq16 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq16 []).getD (qidx 2) zeroBox).hi ≤ (32788:ℚ)/3125 := by decide +kernel
  have hg2 : Holds ((2678837:ℝ)/500000) ((32788:ℝ)/3125) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (2678837:ℝ)/500000 ≤ (((results pq16 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((33:ℝ)/50) ((67:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((88401621:ℝ)/25000000) ((549199:ℝ)/78125) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((133:ℝ)/100) ((67:ℝ)/50) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((356285321:ℝ)/50000000) ((1098398:ℝ)/78125) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox17 (x : ℝ) (hl : ((17:ℝ)/100)≤x) (hu : x≤((9:ℝ)/50)) :
    |turnPoly x|≤((87:ℝ)/10) ∧ |turnPoly (1-x)|≤((29:ℝ)/2) := by

  have hq0 := rawBox17 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (9183:ℚ)/1000000 ≤ ((results pq17 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq17 []).getD (qidx 0) zeroBox).hi ≤ (6483:ℚ)/500000 := by decide +kernel
  have hg0 : Holds ((9183:ℝ)/1000000) ((6483:ℝ)/500000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (9183:ℝ)/1000000 ≤ (((results pq17 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox17 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (292363:ℚ)/1000000 ≤ ((results pq17 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq17 []).getD (qidx 1) zeroBox).hi ≤ (14509:ℚ)/31250 := by decide +kernel
  have hg1 : Holds ((292363:ℝ)/1000000) ((14509:ℝ)/31250) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (292363:ℝ)/1000000 ≤ (((results pq17 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox17 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (6053717:ℚ)/1000000 ≤ ((results pq17 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq17 []).getD (qidx 2) zeroBox).hi ≤ (1415891:ℚ)/125000 := by decide +kernel
  have hg2 : Holds ((6053717:ℝ)/1000000) ((1415891:ℝ)/125000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (6053717:ℝ)/1000000 ≤ (((results pq17 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((67:ℝ)/100) ((17:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((405599039:ℝ)/100000000) ((24070147:ℝ)/3125000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((33:ℝ)/25) ((133:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((199772661:ℝ)/25000000) ((188313503:ℝ)/12500000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox18 (x : ℝ) (hl : ((9:ℝ)/50)≤x) (hu : x≤((19:ℝ)/100)) :
    |turnPoly x|≤((47:ℝ)/5) ∧ |turnPoly (1-x)|≤((151:ℝ)/10) := by

  have hq0 := rawBox18 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (6431:ℚ)/500000 ≤ ((results pq18 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq18 []).getD (qidx 0) zeroBox).hi ≤ (17567:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((6431:ℝ)/500000) ((17567:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (6431:ℝ)/500000 ≤ (((results pq18 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox18 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (73597:ℚ)/200000 ≤ ((results pq18 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq18 []).getD (qidx 1) zeroBox).hi ≤ (140651:ℚ)/250000 := by decide +kernel
  have hg1 : Holds ((73597:ℝ)/200000) ((140651:ℝ)/250000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (73597:ℝ)/200000 ≤ (((results pq18 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox18 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1656667:ℚ)/250000 ≤ ((results pq18 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq18 []).getD (qidx 2) zeroBox).hi ≤ (1195751:ℚ)/100000 := by decide +kernel
  have hg2 : Holds ((1656667:ℝ)/250000) ((1195751:ℝ)/100000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1656667:ℝ)/250000 ≤ (((results pq18 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((17:ℝ)/25) ((69:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((28163339:ℝ)/6250000) ((82506819:ℝ)/10000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((131:ℝ)/100) ((33:ℝ)/25) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((217023377:ℝ)/25000000) ((39459783:ℝ)/2500000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox19 (x : ℝ) (hl : ((19:ℝ)/100)≤x) (hu : x≤((1:ℝ)/5)) :
    |turnPoly x|≤((101:ℝ)/10) ∧ |turnPoly (1-x)|≤((77:ℝ)/5) := by

  have hq0 := rawBox19 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (4349:ℚ)/250000 ≤ ((results pq19 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq19 []).getD (qidx 0) zeroBox).hi ≤ (23101:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((4349:ℝ)/250000) ((23101:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (4349:ℝ)/250000 ≤ (((results pq19 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox19 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (112381:ℚ)/250000 ≤ ((results pq19 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq19 []).getD (qidx 1) zeroBox).hi ≤ (332823:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((112381:ℝ)/250000) ((332823:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (112381:ℝ)/250000 ≤ (((results pq19 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox19 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (7061437:ℚ)/1000000 ≤ ((results pq19 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq19 []).getD (qidx 2) zeroBox).hi ≤ (6192017:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((7061437:ℝ)/1000000) ((6192017:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (7061437:ℝ)/1000000 ≤ (((results pq19 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((69:ℝ)/100) ((7:ℝ)/10) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((487239153:ℝ)/100000000) ((43344119:ℝ)/5000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((13:ℝ)/10) ((131:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((91798681:ℝ)/10000000) ((811154227:ℝ)/50000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox20 (x : ℝ) (hl : ((1:ℝ)/5)≤x) (hu : x≤((21:ℝ)/100)) :
    |turnPoly x|≤((53:ℝ)/5) ∧ |turnPoly (1-x)|≤((77:ℝ)/5) := by

  have hq0 := rawBox20 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (5709:ℚ)/250000 ≤ ((results pq20 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq20 []).getD (qidx 0) zeroBox).hi ≤ (29609:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((5709:ℝ)/250000) ((29609:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (5709:ℝ)/250000 ≤ (((results pq20 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox20 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (535391:ℚ)/1000000 ≤ ((results pq20 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq20 []).getD (qidx 1) zeroBox).hi ≤ (38581:ℚ)/50000 := by decide +kernel
  have hg1 : Holds ((535391:ℝ)/1000000) ((38581:ℝ)/50000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (535391:ℝ)/1000000 ≤ (((results pq20 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox20 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (3676391:ℚ)/500000 ≤ ((results pq20 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq20 []).getD (qidx 2) zeroBox).hi ≤ (3153923:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((3676391:ℝ)/500000) ((3153923:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (3676391:ℝ)/500000 ≤ (((results pq20 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((7:ℝ)/10) ((71:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((25734737:ℝ)/5000000) ((223928533:ℝ)/25000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((129:ℝ)/100) ((13:ℝ)/10) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((474254439:ℝ)/50000000) ((41000999:ℝ)/2500000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox21 (x : ℝ) (hl : ((21:ℝ)/100)≤x) (hu : x≤((11:ℝ)/50)) :
    |turnPoly x|≤((109:ℝ)/10) ∧ |turnPoly (1-x)|≤((151:ℝ)/10) := by

  have hq0 := rawBox21 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (913:ℚ)/31250 ≤ ((results pq21 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq21 []).getD (qidx 0) zeroBox).hi ≤ (7423:ℚ)/200000 := by decide +kernel
  have hg0 : Holds ((913:ℝ)/31250) ((7423:ℝ)/200000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (913:ℝ)/31250 ≤ (((results pq21 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox21 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (124799:ℚ)/200000 ≤ ((results pq21 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq21 []).getD (qidx 1) zeroBox).hi ≤ (109853:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((124799:ℝ)/200000) ((109853:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (124799:ℝ)/200000 ≤ (((results pq21 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox21 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1875871:ℚ)/250000 ≤ ((results pq21 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq21 []).getD (qidx 2) zeroBox).hi ≤ (12667393:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((1875871:ℝ)/250000) ((12667393:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1875871:ℝ)/250000 ≤ (((results pq21 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((71:ℝ)/100) ((18:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((133186841:ℝ)/25000000) ((114006537:ℝ)/12500000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((32:ℝ)/25) ((129:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((3751742:ℝ)/390625) ((1634093697:ℝ)/100000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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
