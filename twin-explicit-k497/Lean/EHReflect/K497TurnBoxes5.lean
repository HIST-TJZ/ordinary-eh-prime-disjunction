import EHReflect.K497TurnPoly
import EHReflect.ABudgetCurvatureBoxes
import EHReflect.RadiusSharpProfileJet
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem turnBox36 (x : ℝ) (hl : ((9:ℝ)/25)≤x) (hu : x≤((37:ℝ)/100)) :
    |turnPoly x|≤((83:ℝ)/10) ∧ |turnPoly (1-x)|≤((12:ℝ)/5) := by

  have hq0 := rawBox36 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (224759:ℚ)/1000000 ≤ ((results pq36 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq36 []).getD (qidx 0) zeroBox).hi ≤ (125677:ℚ)/500000 := by decide +kernel
  have hg0 : Holds ((224759:ℝ)/1000000) ((125677:ℝ)/500000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (224759:ℝ)/1000000 ≤ (((results pq36 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox36 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (162547:ℚ)/100000 ≤ ((results pq36 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq36 []).getD (qidx 1) zeroBox).hi ≤ (1004579:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((162547:ℝ)/100000) ((1004579:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (162547:ℝ)/100000 ≤ (((results pq36 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox36 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (533649:ℚ)/250000 ≤ ((results pq36 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq36 []).getD (qidx 2) zeroBox).hi ≤ (2443297:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((533649:ℝ)/250000) ((2443297:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (533649:ℝ)/250000 ≤ (((results pq36 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((43:ℝ)/50) ((87:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((22946907:ℝ)/12500000) ((212566839:ℝ)/50000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((113:ℝ)/100) ((57:ℝ)/50) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((60302337:ℝ)/25000000) ((139267929:ℝ)/25000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox37 (x : ℝ) (hl : ((37:ℝ)/100)≤x) (hu : x≤((19:ℝ)/50)) :
    |turnPoly x|≤((8:ℝ)/1) ∧ |turnPoly (1-x)|≤((11:ℝ)/5) := by

  have hq0 := rawBox37 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (242453:ℚ)/1000000 ≤ ((results pq37 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq37 []).getD (qidx 0) zeroBox).hi ≤ (270207:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((242453:ℝ)/1000000) ((270207:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (242453:ℝ)/1000000 ≤ (((results pq37 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox37 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1656057:ℚ)/1000000 ≤ ((results pq37 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq37 []).getD (qidx 1) zeroBox).hi ≤ (51063:ℚ)/25000 := by decide +kernel
  have hg1 : Holds ((1656057:ℝ)/1000000) ((51063:ℝ)/25000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1656057:ℝ)/1000000 ≤ (((results pq37 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox37 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1768957:ℚ)/1000000 ≤ ((results pq37 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq37 []).getD (qidx 2) zeroBox).hi ≤ (440823:ℚ)/100000 := by decide +kernel
  have hg2 : Holds ((1768957:ℝ)/1000000) ((440823:ℝ)/100000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1768957:ℝ)/1000000 ≤ (((results pq37 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((87:ℝ)/100) ((22:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((153899259:ℝ)/100000000) ((4849053:ℝ)/1250000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((28:ℝ)/25) ((113:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((12382699:ℝ)/6250000) ((49812999:ℝ)/10000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox38 (x : ℝ) (hl : ((19:ℝ)/50)≤x) (hu : x≤((39:ℝ)/100)) :
    |turnPoly x|≤((77:ℝ)/10) ∧ |turnPoly (1-x)|≤((13:ℝ)/5) := by

  have hq0 := rawBox38 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (130231:ℚ)/500000 ≤ ((results pq38 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq38 []).getD (qidx 0) zeroBox).hi ≤ (36169:ℚ)/125000 := by decide +kernel
  have hg0 : Holds ((130231:ℝ)/500000) ((36169:ℝ)/125000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (130231:ℝ)/500000 ≤ (((results pq38 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox38 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1682909:ℚ)/1000000 ≤ ((results pq38 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq38 []).getD (qidx 1) zeroBox).hi ≤ (1035887:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((1682909:ℝ)/1000000) ((1035887:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1682909:ℝ)/1000000 ≤ (((results pq38 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox38 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (286727:ℚ)/200000 ≤ ((results pq38 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq38 []).getD (qidx 2) zeroBox).hi ≤ (1983201:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((286727:ℝ)/200000) ((1983201:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (286727:ℝ)/200000 ≤ (((results pq38 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((22:ℝ)/25) ((89:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((3153997:ℝ)/2500000) ((176504889:ℝ)/50000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((111:ℝ)/100) ((28:ℝ)/25) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((31826697:ℝ)/20000000) ((13882407:ℝ)/3125000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox39 (x : ℝ) (hl : ((39:ℝ)/100)≤x) (hu : x≤((2:ℝ)/5)) :
    |turnPoly x|≤((37:ℝ)/5) ∧ |turnPoly (1-x)|≤((3:ℝ)/1) := by

  have hq0 := rawBox39 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (69687:ℚ)/250000 ≤ ((results pq39 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq39 []).getD (qidx 0) zeroBox).hi ≤ (308749:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((69687:ℝ)/250000) ((308749:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (69687:ℝ)/250000 ≤ (((results pq39 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox39 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1706313:ℚ)/1000000 ≤ ((results pq39 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq39 []).getD (qidx 1) zeroBox).hi ≤ (2097271:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1706313:ℝ)/1000000) ((2097271:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1706313:ℝ)/1000000 ≤ (((results pq39 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox39 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (563959:ℚ)/500000 ≤ ((results pq39 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq39 []).getD (qidx 2) zeroBox).hi ≤ (1780253:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((563959:ℝ)/500000) ((1780253:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (563959:ℝ)/500000 ≤ (((results pq39 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((89:ℝ)/100) ((9:ℝ)/10) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((50192351:ℝ)/50000000) ((16022277:ℝ)/5000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((11:ℝ)/10) ((111:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((6203549:ℝ)/5000000) ((197608083:ℝ)/50000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox40 (x : ℝ) (hl : ((2:ℝ)/5)≤x) (hu : x≤((41:ℝ)/100)) :
    |turnPoly x|≤((36:ℝ)/5) ∧ |turnPoly (1-x)|≤((17:ℝ)/5) := by

  have hq0 := rawBox40 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (148639:ℚ)/500000 ≤ ((results pq40 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq40 []).getD (qidx 0) zeroBox).hi ≤ (328363:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((148639:ℝ)/500000) ((328363:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (148639:ℝ)/500000 ≤ (((results pq40 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox40 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1726547:ℚ)/1000000 ≤ ((results pq40 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq40 []).getD (qidx 1) zeroBox).hi ≤ (2119349:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1726547:ℝ)/1000000) ((2119349:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1726547:ℝ)/1000000 ≤ (((results pq40 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox40 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (850441:ℚ)/1000000 ≤ ((results pq40 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq40 []).getD (qidx 2) zeroBox).hi ≤ (797303:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((850441:ℝ)/1000000) ((797303:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (850441:ℝ)/1000000 ≤ (((results pq40 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((9:ℝ)/10) ((91:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((7653969:ℝ)/10000000) ((72554573:ℝ)/25000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((109:ℝ)/100) ((11:ℝ)/10) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((92698069:ℝ)/100000000) ((8770333:ℝ)/2500000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox41 (x : ℝ) (hl : ((41:ℝ)/100)≤x) (hu : x≤((21:ℝ)/50)) :
    |turnPoly x|≤((69:ℝ)/10) ∧ |turnPoly (1-x)|≤((37:ℝ)/10) := by

  have hq0 := rawBox41 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (316019:ℚ)/1000000 ≤ ((results pq41 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq41 []).getD (qidx 0) zeroBox).hi ≤ (348163:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((316019:ℝ)/1000000) ((348163:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (316019:ℝ)/1000000 ≤ (((results pq41 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox41 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (871939:ℚ)/500000 ≤ ((results pq41 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq41 []).getD (qidx 1) zeroBox).hi ≤ (267291:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((871939:ℝ)/500000) ((267291:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (871939:ℝ)/500000 ≤ (((results pq41 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox41 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (599327:ℚ)/1000000 ≤ ((results pq41 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq41 []).getD (qidx 2) zeroBox).hi ≤ (285061:ℚ)/100000 := by decide +kernel
  have hg2 : Holds ((599327:ℝ)/1000000) ((285061:ℝ)/100000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (599327:ℝ)/1000000 ≤ (((results pq41 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((91:ℝ)/100) ((23:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((54538757:ℝ)/100000000) ((6556403:ℝ)/2500000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((27:ℝ)/25) ((109:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((16181829:ℝ)/25000000) ((31071649:ℝ)/10000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox42 (x : ℝ) (hl : ((21:ℝ)/50)≤x) (hu : x≤((43:ℝ)/100)) :
    |turnPoly x|≤((67:ℝ)/10) ∧ |turnPoly (1-x)|≤((4:ℝ)/1) := by

  have hq0 := rawBox42 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (10467:ℚ)/31250 ≤ ((results pq42 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq42 []).getD (qidx 0) zeroBox).hi ≤ (368119:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((10467:ℝ)/31250) ((368119:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (10467:ℝ)/31250 ≤ (((results pq42 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox42 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (219819:ℚ)/125000 ≤ ((results pq42 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq42 []).getD (qidx 1) zeroBox).hi ≤ (2154507:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((219819:ℝ)/125000) ((2154507:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (219819:ℝ)/125000 ≤ (((results pq42 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox42 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (186149:ℚ)/500000 ≤ ((results pq42 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq42 []).getD (qidx 2) zeroBox).hi ≤ (1271163:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((186149:ℝ)/500000) ((1271163:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (186149:ℝ)/500000 ≤ (((results pq42 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((23:ℝ)/25) ((93:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((4281427:ℝ)/12500000) ((118218159:ℝ)/50000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((107:ℝ)/100) ((27:ℝ)/25) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((19917943:ℝ)/50000000) ((34321401:ℝ)/12500000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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
