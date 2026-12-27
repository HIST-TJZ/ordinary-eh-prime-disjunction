import EHReflect.K497TurnPoly
import EHReflect.ABudgetCurvatureBoxes
import EHReflect.RadiusSharpProfileJet
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem turnBox43 (x : ℝ) (hl : ((43:ℝ)/100)≤x) (hu : x≤((11:ℝ)/25)) :
    |turnPoly x|≤((13:ℝ)/2) ∧ |turnPoly (1-x)|≤((21:ℝ)/5) := by

  have hq0 := rawBox43 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (14161:ℚ)/40000 ≤ ((results pq43 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq43 []).getD (qidx 0) zeroBox).hi ≤ (97051:ℚ)/250000 := by decide +kernel
  have hg0 : Holds ((14161:ℝ)/40000) ((97051:ℝ)/250000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (14161:ℝ)/40000 ≤ (((results pq43 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox43 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (221349:ℚ)/125000 ≤ ((results pq43 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq43 []).getD (qidx 1) zeroBox).hi ≤ (2168157:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((221349:ℝ)/125000) ((2168157:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (221349:ℝ)/125000 ≤ (((results pq43 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox43 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (166777:ℚ)/1000000 ≤ ((results pq43 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq43 []).getD (qidx 2) zeroBox).hi ≤ (2261629:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((166777:ℝ)/1000000) ((2261629:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (166777:ℝ)/1000000 ≤ (((results pq43 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((93:ℝ)/100) ((47:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((15510261:ℝ)/100000000) ((106296563:ℝ)/50000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((53:ℝ)/50) ((107:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((8839181:ℝ)/50000000) ((241994303:ℝ)/100000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox44 (x : ℝ) (hl : ((11:ℝ)/25)≤x) (hu : x≤((9:ℝ)/20)) :
    |turnPoly x|≤((63:ℝ)/10) ∧ |turnPoly (1-x)|≤((22:ℝ)/5) := by

  have hq0 := rawBox44 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (186619:ℚ)/500000 ≤ ((results pq44 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq44 []).getD (qidx 0) zeroBox).hi ≤ (81679:ℚ)/200000 := by decide +kernel
  have hg0 : Holds ((186619:ℝ)/500000) ((81679:ℝ)/200000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (186619:ℝ)/500000 ≤ (((results pq44 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox44 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (890399:ℚ)/500000 ≤ ((results pq44 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq44 []).getD (qidx 1) zeroBox).hi ≤ (6811:ℚ)/3125 := by decide +kernel
  have hg1 : Holds ((890399:ℝ)/500000) ((6811:ℝ)/3125) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (890399:ℝ)/500000 ≤ (((results pq44 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox44 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-10423:ℚ)/500000 ≤ ((results pq44 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq44 []).getD (qidx 2) zeroBox).hi ≤ (2005509:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((-10423:ℝ)/500000) ((2005509:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-10423:ℝ)/500000 ≤ (((results pq44 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((47:ℝ)/50) ((19:ℝ)/20) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((-198037:ℝ)/10000000) ((38104671:ℝ)/20000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((21:ℝ)/20) ((53:ℝ)/50) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((-552419:ℝ)/25000000) ((106291977:ℝ)/50000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox45 (x : ℝ) (hl : ((9:ℝ)/20)≤x) (hu : x≤((23:ℝ)/50)) :
    |turnPoly x|≤((61:ℝ)/10) ∧ |turnPoly (1-x)|≤((23:ℝ)/5) := by

  have hq0 := rawBox45 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (392563:ℚ)/1000000 ≤ ((results pq45 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq45 []).getD (qidx 0) zeroBox).hi ≤ (107167:ℚ)/250000 := by decide +kernel
  have hg0 : Holds ((392563:ℝ)/1000000) ((107167:ℝ)/250000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (392563:ℝ)/1000000 ≤ (((results pq45 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox45 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (89437:ℚ)/50000 ≤ ((results pq45 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq45 []).getD (qidx 1) zeroBox).hi ≤ (273601:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((89437:ℝ)/50000) ((273601:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (89437:ℝ)/50000 ≤ (((results pq45 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox45 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-4971:ℚ)/25000 ≤ ((results pq45 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq45 []).getD (qidx 2) zeroBox).hi ≤ (7083:ℚ)/4000 := by decide +kernel
  have hg2 : Holds ((-4971:ℝ)/25000) ((7083:ℝ)/4000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-4971:ℝ)/25000 ≤ (((results pq45 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((19:ℝ)/20) ((24:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((-14913:ℝ)/78125) ((21249:ℝ)/12500) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((26:ℝ)/25) ((21:ℝ)/20) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((-104391:ℝ)/500000) ((148743:ℝ)/80000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox46 (x : ℝ) (hl : ((23:ℝ)/50)≤x) (hu : x≤((47:ℝ)/100)) :
    |turnPoly x|≤((6:ℝ)/1) ∧ |turnPoly (1-x)|≤((24:ℝ)/5) := by

  have hq0 := rawBox46 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (205989:ℚ)/500000 ≤ ((results pq46 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq46 []).getD (qidx 0) zeroBox).hi ≤ (112251:ℚ)/250000 := by decide +kernel
  have hg0 : Holds ((205989:ℝ)/500000) ((112251:ℝ)/250000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (205989:ℝ)/500000 ≤ (((results pq46 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox46 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (897381:ℚ)/500000 ≤ ((results pq46 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq46 []).getD (qidx 1) zeroBox).hi ≤ (1098099:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((897381:ℝ)/500000) ((1098099:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (897381:ℝ)/500000 ≤ (((results pq46 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox46 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-90921:ℚ)/250000 ≤ ((results pq46 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq46 []).getD (qidx 2) zeroBox).hi ≤ (778129:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((-90921:ℝ)/250000) ((778129:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-90921:ℝ)/250000 ≤ (((results pq46 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((24:ℝ)/25) ((97:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((-8819337:ℝ)/25000000) ((75478513:ℝ)/50000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((103:ℝ)/100) ((26:ℝ)/25) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((-1181973:ℝ)/3125000) ((10115677:ℝ)/6250000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox47 (x : ℝ) (hl : ((47:ℝ)/100)≤x) (hu : x≤((12:ℝ)/25)) :
    |turnPoly x|≤((29:ℝ)/5) ∧ |turnPoly (1-x)|≤((5:ℝ)/1) := by

  have hq0 := rawBox47 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (215733:ℚ)/500000 ≤ ((results pq47 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq47 []).getD (qidx 0) zeroBox).hi ≤ (58673:ℚ)/125000 := by decide +kernel
  have hg0 : Holds ((215733:ℝ)/500000) ((58673:ℝ)/125000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (215733:ℝ)/500000 ≤ (((results pq47 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox47 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (899487:ℚ)/500000 ≤ ((results pq47 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq47 []).getD (qidx 1) zeroBox).hi ≤ (440367:ℚ)/200000 := by decide +kernel
  have hg1 : Holds ((899487:ℝ)/500000) ((440367:ℝ)/200000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (899487:ℝ)/500000 ≤ (((results pq47 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox47 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-259311:ℚ)/500000 ≤ ((results pq47 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq47 []).getD (qidx 2) zeroBox).hi ≤ (678159:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((-259311:ℝ)/500000) ((678159:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-259311:ℝ)/500000 ≤ (((results pq47 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((97:ℝ)/100) ((49:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((-12706239:ℝ)/25000000) ((33229791:ℝ)/25000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((51:ℝ)/50) ((103:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((-26709033:ℝ)/50000000) ((69850377:ℝ)/50000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox48 (x : ℝ) (hl : ((12:ℝ)/25)≤x) (hu : x≤((49:ℝ)/100)) :
    |turnPoly x|≤((28:ℝ)/5) ∧ |turnPoly (1-x)|≤((51:ℝ)/10) := by

  have hq0 := rawBox48 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (45101:ℚ)/100000 ≤ ((results pq48 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq48 []).getD (qidx 0) zeroBox).hi ≤ (489789:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((45101:ℝ)/100000) ((489789:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (45101:ℝ)/100000 ≤ (((results pq48 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox48 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1801461:ℚ)/1000000 ≤ ((results pq48 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq48 []).getD (qidx 1) zeroBox).hi ≤ (2205827:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1801461:ℝ)/1000000) ((2205827:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1801461:ℝ)/1000000 ≤ (((results pq48 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox48 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-666939:ℚ)/1000000 ≤ ((results pq48 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq48 []).getD (qidx 2) zeroBox).hi ≤ (233287:ℚ)/200000 := by decide +kernel
  have hg2 : Holds ((-666939:ℝ)/1000000) ((233287:ℝ)/200000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-666939:ℝ)/1000000 ≤ (((results pq48 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((49:ℝ)/50) ((99:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((-66026961:ℝ)/100000000) ((23095413:ℝ)/20000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((101:ℝ)/100) ((51:ℝ)/50) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((-34013889:ℝ)/50000000) ((11897637:ℝ)/10000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox49 (x : ℝ) (hl : ((49:ℝ)/100)≤x) (hu : x≤((1:ℝ)/2)) :
    |turnPoly x|≤((27:ℝ)/5) ∧ |turnPoly (1-x)|≤((53:ℝ)/10) := by

  have hq0 := rawBox49 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (7353:ℚ)/15625 ≤ ((results pq49 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq49 []).getD (qidx 0) zeroBox).hi ≤ (510203:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((7353:ℝ)/15625) ((510203:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (7353:ℝ)/15625 ≤ (((results pq49 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox49 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (56321:ℚ)/31250 ≤ ((results pq49 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq49 []).getD (qidx 1) zeroBox).hi ≤ (2208247:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((56321:ℝ)/31250) ((2208247:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (56321:ℝ)/31250 ≤ (((results pq49 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox49 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-162389:ℚ)/200000 ≤ ((results pq49 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq49 []).getD (qidx 2) zeroBox).hi ≤ (982899:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((-162389:ℝ)/200000) ((982899:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-162389:ℝ)/200000 ≤ (((results pq49 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((99:ℝ)/100) ((1:ℝ)/1) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((-162389:ℝ)/200000) ((982899:ℝ)/1000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((1:ℝ)/1) ((101:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((-16401289:ℝ)/20000000) ((99272799:ℝ)/100000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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
