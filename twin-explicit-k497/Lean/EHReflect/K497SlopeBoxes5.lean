import EHReflect.K497K1Integer
import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem slopeBox36 (x : ℝ) (hl : ((9:ℝ)/25)≤x) (hu : x≤((37:ℝ)/100)) :
    Holds (-131028/65536:ℝ) (-106342/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-200913/65536:ℝ) (-169438/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((43:ℝ)/50) ((87:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((6989521:ℝ)/5000000) ((87398373:ℝ)/50000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((113:ℝ)/100) ((57:ℝ)/50) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((374323:ℝ)/500000) ((775241:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((162547:ℝ)/100000) ((1004579:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((18367811:ℝ)/10000000) ((57261003:ℝ)/25000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox37 (x : ℝ) (hl : ((37:ℝ)/100)≤x) (hu : x≤((19:ℝ)/50)) :
    Holds (-135504/65536:ℝ) (-110311/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-200907/65536:ℝ) (-169382/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((87:ℝ)/100) ((22:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((144076959:ℝ)/100000000) ((561693:ℝ)/312500) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((28:ℝ)/25) ((113:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((729793:ℝ)/1000000) ((757547:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((1656057:ℝ)/1000000) ((51063:ℝ)/25000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((11592399:ℝ)/6250000) ((5770119:ℝ)/2500000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox38 (x : ℝ) (hl : ((19:ℝ)/50)≤x) (hu : x≤((39:ℝ)/100)) :
    Holds (-139804/65536:ℝ) (-114125/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-200536/65536:ℝ) (-168996/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((22:ℝ)/25) ((89:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((18511999:ℝ)/12500000) ((92193943:ℝ)/50000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((111:ℝ)/100) ((28:ℝ)/25) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((88831:ℝ)/125000) ((369769:ℝ)/500000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((1682909:ℝ)/1000000) ((1035887:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((186802899:ℝ)/100000000) ((7251209:ℝ)/3125000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox39 (x : ℝ) (hl : ((39:ℝ)/100)≤x) (hu : x≤((2:ℝ)/5)) :
    Holds (-143937/65536:ℝ) (-117792/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-199834/65536:ℝ) (-168309/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((89:ℝ)/100) ((9:ℝ)/10) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((151861857:ℝ)/100000000) ((18875439:ℝ)/10000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((11:ℝ)/10) ((111:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((691251:ℝ)/1000000) ((180313:ℝ)/250000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((1706313:ℝ)/1000000) ((2097271:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((18769443:ℝ)/10000000) ((232797081:ℝ)/100000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox40 (x : ℝ) (hl : ((2:ℝ)/5)≤x) (hu : x≤((41:ℝ)/100)) :
    Holds (-147913/65536:ℝ) (-121318/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-198837/65536:ℝ) (-167350/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((9:ℝ)/10) ((91:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((15538923:ℝ)/10000000) ((192860759:ℝ)/100000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((109:ℝ)/100) ((11:ℝ)/10) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((671637:ℝ)/1000000) ((351361:ℝ)/500000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((1726547:ℝ)/1000000) ((2119349:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((188193623:ℝ)/100000000) ((23312839:ℝ)/10000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox41 (x : ℝ) (hl : ((41:ℝ)/100)≤x) (hu : x≤((21:ℝ)/50)) :
    Holds (-151744/65536:ℝ) (-124711/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-197576/65536:ℝ) (-166148/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((91:ℝ)/100) ((23:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((79346449:ℝ)/50000000) ((6147693:ℝ)/3125000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((27:ℝ)/25) ((109:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((651837:ℝ)/1000000) ((683981:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((871939:ℝ)/500000) ((267291:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((23542353:ℝ)/12500000) ((29134719:ℝ)/12500000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox42 (x : ℝ) (hl : ((21:ℝ)/50)≤x) (hu : x≤((43:ℝ)/100)) :
    Holds (-155439/65536:ℝ) (-127979/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-196079/65536:ℝ) (-164726/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((23:ℝ)/25) ((93:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((5055837:ℝ)/3125000) ((200369151:ℝ)/100000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((107:ℝ)/100) ((27:ℝ)/25) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((631881:ℝ)/1000000) ((20783:ℝ)/31250) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((219819:ℝ)/125000) ((2154507:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((23520633:ℝ)/12500000) ((58171689:ℝ)/25000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

end EHReflect.Resolution.ABudget
