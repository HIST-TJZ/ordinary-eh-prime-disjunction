import EHReflect.K497K1Integer
import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem slopeBox43 (x : ℝ) (hl : ((43:ℝ)/100)≤x) (hu : x≤((11:ℝ)/25)) :
    Holds (-159009/65536:ℝ) (-131128/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-194374/65536:ℝ) (-163108/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((93:ℝ)/100) ((47:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((20585457:ℝ)/12500000) ((101903379:ℝ)/50000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((53:ℝ)/50) ((107:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((152949:ℝ)/250000) ((25839:ℝ)/40000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((221349:ℝ)/125000) ((2168157:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((11731497:ℝ)/6250000) ((231992799:ℝ)/100000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox44 (x : ℝ) (hl : ((11:ℝ)/25)≤x) (hu : x≤((9:ℝ)/20)) :
    Holds (-162460/65536:ℝ) (-134164/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-192483/65536:ℝ) (-161313/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((47:ℝ)/50) ((19:ℝ)/20) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((41848753:ℝ)/25000000) ((129409:ℝ)/62500) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((21:ℝ)/20) ((53:ℝ)/50) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((118321:ℝ)/200000) ((313381:ℝ)/500000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((890399:ℝ)/500000) ((6811:ℝ)/3125) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((18698379:ℝ)/10000000) ((360983:ℝ)/156250) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox45 (x : ℝ) (hl : ((9:ℝ)/20)≤x) (hu : x≤((23:ℝ)/50)) :
    Holds (-165802/65536:ℝ) (-137092/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-190427/65536:ℝ) (-159358/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((19:ℝ)/20) ((24:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((1699303:ℝ)/1000000) ((820803:ℝ)/390625) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((26:ℝ)/25) ((21:ℝ)/20) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((142833:ℝ)/250000) ((607437:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((89437:ℝ)/50000) ((273601:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((1162681:ℝ)/625000) ((5745621:ℝ)/2500000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox46 (x : ℝ) (hl : ((23:ℝ)/50)≤x) (hu : x≤((47:ℝ)/100)) :
    Holds (-169039/65536:ℝ) (-139916/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-188224/65536:ℝ) (-157260/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((24:ℝ)/25) ((97:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((2692143:ℝ)/1562500) ((106515603:ℝ)/50000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((103:ℝ)/100) ((26:ℝ)/25) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((137749:ℝ)/250000) ((294011:ℝ)/500000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((897381:ℝ)/500000) ((1098099:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((92430243:ℝ)/50000000) ((14275287:ℝ)/6250000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox47 (x : ℝ) (hl : ((47:ℝ)/100)≤x) (hu : x≤((12:ℝ)/25)) :
    Holds (-172176/65536:ℝ) (-142637/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-185888/65536:ℝ) (-155029/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((97:ℝ)/100) ((49:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((87250239:ℝ)/50000000) ((21577983:ℝ)/10000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((51:ℝ)/50) ((103:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((66327:ℝ)/125000) ((284267:ℝ)/500000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((899487:ℝ)/500000) ((440367:ℝ)/200000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((45873837:ℝ)/25000000) ((45357801:ℝ)/20000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox48 (x : ℝ) (hl : ((12:ℝ)/25)≤x) (hu : x≤((49:ℝ)/100)) :
    Holds (-175215/65536:ℝ) (-145256/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-183431/65536:ℝ) (-152678/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((49:ℝ)/50) ((99:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((88271589:ℝ)/50000000) ((218376873:ℝ)/100000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((101:ℝ)/100) ((51:ℝ)/50) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((510211:ℝ)/1000000) ((54899:ℝ)/100000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((1801461:ℝ)/1000000) ((2205827:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((181947561:ℝ)/100000000) ((112497177:ℝ)/50000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox49 (x : ℝ) (hl : ((49:ℝ)/100)≤x) (hu : x≤((1:ℝ)/2)) :
    Holds (-178157/65536:ℝ) (-147773/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-180863/65536:ℝ) (-150213/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((99:ℝ)/100) ((1:ℝ)/1) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((5575779:ℝ)/3125000) ((2208247:ℝ)/1000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((1:ℝ)/1) ((101:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((489797:ℝ)/1000000) ((8272:ℝ)/15625) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((56321:ℝ)/31250) ((2208247:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((56321:ℝ)/31250) ((223032947:ℝ)/100000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

end EHReflect.Resolution.ABudget
