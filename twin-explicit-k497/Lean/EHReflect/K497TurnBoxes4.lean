import EHReflect.K497TurnPoly
import EHReflect.ABudgetCurvatureBoxes
import EHReflect.RadiusSharpProfileJet
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem turnBox29 (x : ℝ) (hl : ((29:ℝ)/100)≤x) (hu : x≤((3:ℝ)/10)) :
    |turnPoly x|≤((53:ℝ)/5) ∧ |turnPoly (1-x)|≤((17:ℝ)/2) := by

  have hq0 := rawBox29 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (113493:ℚ)/1000000 ≤ ((results pq29 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq29 []).getD (qidx 0) zeroBox).hi ≤ (6571:ℚ)/50000 := by decide +kernel
  have hg0 : Holds ((113493:ℝ)/1000000) ((6571:ℝ)/50000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (113493:ℝ)/1000000 ≤ (((results pq29 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox29 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (256357:ℚ)/200000 ≤ ((results pq29 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq29 []).getD (qidx 1) zeroBox).hi ≤ (1633189:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((256357:ℝ)/200000) ((1633189:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (256357:ℝ)/200000 ≤ (((results pq29 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox29 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (657387:ℚ)/125000 ≤ ((results pq29 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq29 []).getD (qidx 2) zeroBox).hi ≤ (4538387:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((657387:ℝ)/125000) ((4538387:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (657387:ℝ)/125000 ≤ (((results pq29 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((79:ℝ)/100) ((4:ℝ)/5) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((51933573:ℝ)/12500000) ((4538387:ℝ)/625000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((6:ℝ)/5) ((121:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((1972161:ℝ)/312500) ((549144827:ℝ)/50000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox30 (x : ℝ) (hl : ((3:ℝ)/10)≤x) (hu : x≤((31:ℝ)/100)) :
    |turnPoly x|≤((103:ℝ)/10) ∧ |turnPoly (1-x)|≤((15:ℝ)/2) := by

  have hq0 := rawBox30 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (31923:ℚ)/250000 ≤ ((results pq30 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq30 []).getD (qidx 0) zeroBox).hi ≤ (1469:ℚ)/10000 := by decide +kernel
  have hg0 : Holds ((31923:ℝ)/250000) ((1469:ℝ)/10000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (31923:ℝ)/250000 ≤ (((results pq30 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox30 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (84123:ℚ)/62500 ≤ ((results pq30 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq30 []).getD (qidx 1) zeroBox).hi ≤ (426001:ℚ)/250000 := by decide +kernel
  have hg1 : Holds ((84123:ℝ)/62500) ((426001:ℝ)/250000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (84123:ℝ)/62500 ≤ (((results pq30 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox30 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (239199:ℚ)/50000 ≤ ((results pq30 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq30 []).getD (qidx 2) zeroBox).hi ≤ (8423417:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((239199:ℝ)/50000) ((8423417:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (239199:ℝ)/50000 ≤ (((results pq30 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((4:ℝ)/5) ((81:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((239199:ℝ)/62500) ((682296777:ℝ)/100000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((119:ℝ)/100) ((6:ℝ)/5) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((28464681:ℝ)/5000000) ((25270251:ℝ)/2500000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox31 (x : ℝ) (hl : ((31:ℝ)/100)≤x) (hu : x≤((8:ℝ)/25)) :
    |turnPoly x|≤((10:ℝ)/1) ∧ |turnPoly (1-x)|≤((13:ℝ)/2) := by

  have hq0 := rawBox31 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (142543:ℚ)/1000000 ≤ ((results pq31 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq31 []).getD (qidx 0) zeroBox).hi ≤ (163023:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((142543:ℝ)/1000000) ((163023:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (142543:ℝ)/1000000 ≤ (((results pq31 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox31 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (175631:ℚ)/125000 ≤ ((results pq31 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq31 []).getD (qidx 1) zeroBox).hi ≤ (1768809:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((175631:ℝ)/125000) ((1768809:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (175631:ℝ)/125000 ≤ (((results pq31 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox31 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (4309549:ℚ)/1000000 ≤ ((results pq31 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq31 []).getD (qidx 2) zeroBox).hi ≤ (3887791:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((4309549:ℝ)/1000000) ((3887791:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (4309549:ℝ)/1000000 ≤ (((results pq31 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((81:ℝ)/100) ((41:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((349073469:ℝ)/100000000) ((159399431:ℝ)/25000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((59:ℝ)/50) ((119:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((254263391:ℝ)/50000000) ((462647129:ℝ)/50000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox32 (x : ℝ) (hl : ((8:ℝ)/25)≤x) (hu : x≤((33:ℝ)/100)) :
    |turnPoly x|≤((48:ℝ)/5) ∧ |turnPoly (1-x)|≤((28:ℝ)/5) := by

  have hq0 := rawBox32 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (78997:ℚ)/500000 ≤ ((results pq32 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq32 []).getD (qidx 0) zeroBox).hi ≤ (179733:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((78997:ℝ)/500000) ((179733:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (78997:ℝ)/500000 ≤ (((results pq32 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox32 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (291809:ℚ)/200000 ≤ ((results pq32 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq32 []).getD (qidx 1) zeroBox).hi ≤ (1827721:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((291809:ℝ)/200000) ((1827721:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (291809:ℝ)/200000 ≤ (((results pq32 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox32 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1922127:ℚ)/500000 ≤ ((results pq32 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq32 []).getD (qidx 2) zeroBox).hi ≤ (7142811:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((1922127:ℝ)/500000) ((7142811:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1922127:ℝ)/500000 ≤ (((results pq32 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((41:ℝ)/50) ((83:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((78807207:ℝ)/25000000) ((592853313:ℝ)/100000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((117:ℝ)/100) ((59:ℝ)/50) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((224888859:ℝ)/50000000) ((421425849:ℝ)/50000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox33 (x : ℝ) (hl : ((33:ℝ)/100)≤x) (hu : x≤((17:ℝ)/50)) :
    |turnPoly x|≤((93:ℝ)/10) ∧ |turnPoly (1-x)|≤((47:ℝ)/10) := by

  have hq0 := rawBox33 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (173991:ℚ)/1000000 ≤ ((results pq33 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq33 []).getD (qidx 0) zeroBox).hi ≤ (196973:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((173991:ℝ)/1000000) ((196973:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (173991:ℝ)/1000000 ≤ (((results pq33 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox33 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1508067:ℚ)/1000000 ≤ ((results pq33 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq33 []).getD (qidx 1) zeroBox).hi ≤ (1880933:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1508067:ℝ)/1000000) ((1880933:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1508067:ℝ)/1000000 ≤ (((results pq33 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox33 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (3394763:ℚ)/1000000 ≤ ((results pq33 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq33 []).getD (qidx 2) zeroBox).hi ≤ (6532641:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((3394763:ℝ)/1000000) ((6532641:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (3394763:ℝ)/1000000 ≤ (((results pq33 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((83:ℝ)/100) ((21:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((281765329:ℝ)/100000000) ((137185461:ℝ)/25000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((29:ℝ)/25) ((117:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((98448127:ℝ)/25000000) ((764318997:ℝ)/100000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox34 (x : ℝ) (hl : ((17:ℝ)/50)≤x) (hu : x≤((7:ℝ)/20)) :
    |turnPoly x|≤((9:ℝ)/1) ∧ |turnPoly (1-x)|≤((19:ℝ)/5) := by

  have hq0 := rawBox34 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (190483:ℚ)/1000000 ≤ ((results pq34 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq34 []).getD (qidx 0) zeroBox).hi ≤ (21469:ℚ)/100000 := by decide +kernel
  have hg0 : Holds ((190483:ℝ)/1000000) ((21469:ℝ)/100000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (190483:ℝ)/1000000 ≤ (((results pq34 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox34 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (77597:ℚ)/50000 ≤ ((results pq34 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq34 []).getD (qidx 1) zeroBox).hi ≤ (30136:ℚ)/15625 := by decide +kernel
  have hg1 : Holds ((77597:ℝ)/50000) ((30136:ℝ)/15625) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (77597:ℝ)/50000 ≤ (((results pq34 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox34 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (118219:ℚ)/40000 ≤ ((results pq34 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq34 []).getD (qidx 2) zeroBox).hi ≤ (5950763:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((118219:ℝ)/40000) ((5950763:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (118219:ℝ)/40000 ≤ (((results pq34 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((21:ℝ)/25) ((17:ℝ)/20) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((2482599:ℝ)/1000000) ((101162971:ℝ)/20000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((23:ℝ)/20) ((29:ℝ)/25) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((2719037:ℝ)/800000) ((172572127:ℝ)/25000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox35 (x : ℝ) (hl : ((7:ℝ)/20)≤x) (hu : x≤((9:ℝ)/25)) :
    |turnPoly x|≤((43:ℝ)/5) ∧ |turnPoly (1-x)|≤((31:ℝ)/10) := by

  have hq0 := rawBox35 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (103711:ℚ)/500000 ≤ ((results pq35 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq35 []).getD (qidx 0) zeroBox).hi ≤ (232833:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((103711:ℝ)/500000) ((232833:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (103711:ℝ)/500000 ≤ (((results pq35 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox35 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1590857:ℚ)/1000000 ≤ ((results pq35 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq35 []).getD (qidx 1) zeroBox).hi ≤ (246417:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((1590857:ℝ)/1000000) ((246417:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1590857:ℝ)/1000000 ≤ (((results pq35 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox35 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (126523:ℚ)/50000 ≤ ((results pq35 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq35 []).getD (qidx 2) zeroBox).hi ≤ (5401217:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((126523:ℝ)/50000) ((5401217:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (126523:ℝ)/50000 ≤ (((results pq35 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((17:ℝ)/20) ((43:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((2150891:ℝ)/1000000) ((232252331:ℝ)/50000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((57:ℝ)/50) ((23:ℝ)/20) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((7211811:ℝ)/2500000) ((124227991:ℝ)/20000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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
