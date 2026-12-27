import EHReflect.K497K1Integer
import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem slopeBoxTail (x : ℝ) (hl : ((0:ℝ)/1)≤x) (hu : x≤((1:ℝ)/50)) :
    Holds (-1/65536:ℝ) (1/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-65537/65536:ℝ) (-65535/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
  have hq0 := rawBoxTail x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (-1:ℚ)/1000000 ≤ ((results tailPQ []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results tailPQ []).getD (qidx 0) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((-1:ℝ)/1000000) ((1:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_tail 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (-1:ℝ)/1000000 ≤ (((results tailPQ []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBoxTail x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (-1:ℚ)/1000000 ≤ ((results tailPQ []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results tailPQ []).getD (qidx 1) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((-1:ℝ)/1000000) ((1:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_tail 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (-1:ℝ)/1000000 ≤ (((results tailPQ []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  constructor
  · have ht : Holds ((1:ℝ)/2) ((13:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((-13:ℝ)/25000000) ((13:ℝ)/25000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((37:ℝ)/25) ((3:ℝ)/2) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((999999:ℝ)/1000000) ((1000001:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((-1:ℝ)/1000000) ((1:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((-3:ℝ)/2000000) ((3:ℝ)/2000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox2 (x : ℝ) (hl : ((1:ℝ)/50)≤x) (hu : x≤((3:ℝ)/100)) :
    Holds (-1/65536:ℝ) (0/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-65537/65536:ℝ) (-65535/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
  have hq0 := rawBox2 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (0:ℚ)/1 ≤ ((results pq2 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq2 []).getD (qidx 0) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq2 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox2 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (0:ℚ)/1 ≤ ((results pq2 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq2 []).getD (qidx 1) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq2 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  constructor
  · have ht : Holds ((13:ℝ)/25) ((53:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((0:ℝ)/1) ((53:ℝ)/100000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((147:ℝ)/100) ((37:ℝ)/25) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((0:ℝ)/1) ((37:ℝ)/25000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox3 (x : ℝ) (hl : ((3:ℝ)/100)≤x) (hu : x≤((1:ℝ)/25)) :
    Holds (-1/65536:ℝ) (0/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-65537/65536:ℝ) (-65535/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
  have hq0 := rawBox3 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (0:ℚ)/1 ≤ ((results pq3 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq3 []).getD (qidx 0) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq3 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox3 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (0:ℚ)/1 ≤ ((results pq3 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq3 []).getD (qidx 1) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq3 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  constructor
  · have ht : Holds ((53:ℝ)/100) ((27:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((0:ℝ)/1) ((27:ℝ)/50000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((73:ℝ)/50) ((147:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((0:ℝ)/1) ((147:ℝ)/100000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox4 (x : ℝ) (hl : ((1:ℝ)/25)≤x) (hu : x≤((1:ℝ)/20)) :
    Holds (-1/65536:ℝ) (0/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-65537/65536:ℝ) (-65535/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
  have hq0 := rawBox4 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (0:ℚ)/1 ≤ ((results pq4 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq4 []).getD (qidx 0) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq4 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox4 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (0:ℚ)/1 ≤ ((results pq4 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq4 []).getD (qidx 1) zeroBox).hi ≤ (1:ℚ)/250000 := by decide +kernel
  have hg1 : Holds ((0:ℝ)/1) ((1:ℝ)/250000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq4 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  constructor
  · have ht : Holds ((27:ℝ)/50) ((11:ℝ)/20) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((0:ℝ)/1) ((11:ℝ)/5000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((29:ℝ)/20) ((73:ℝ)/50) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((0:ℝ)/1) ((1:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((0:ℝ)/1) ((73:ℝ)/12500000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox5 (x : ℝ) (hl : ((1:ℝ)/20)≤x) (hu : x≤((3:ℝ)/50)) :
    Holds (-3/65536:ℝ) (0/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-65543/65536:ℝ) (-65536/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
  have hq0 := rawBox5 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (0:ℚ)/1 ≤ ((results pq5 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq5 []).getD (qidx 0) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq5 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox5 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1:ℚ)/1000000 ≤ ((results pq5 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq5 []).getD (qidx 1) zeroBox).hi ≤ (17:ℚ)/250000 := by decide +kernel
  have hg1 : Holds ((1:ℝ)/1000000) ((17:ℝ)/250000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1:ℝ)/1000000 ≤ (((results pq5 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  constructor
  · have ht : Holds ((11:ℝ)/20) ((14:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((11:ℝ)/20000000) ((119:ℝ)/3125000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((36:ℝ)/25) ((29:ℝ)/20) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((1:ℝ)/1000000) ((17:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((9:ℝ)/6250000) ((493:ℝ)/5000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox6 (x : ℝ) (hl : ((3:ℝ)/50)≤x) (hu : x≤((7:ℝ)/100)) :
    Holds (-20/65536:ℝ) (-1/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-65585/65536:ℝ) (-65539/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
  have hq0 := rawBox6 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (0:ℚ)/1 ≤ ((results pq6 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq6 []).getD (qidx 0) zeroBox).hi ≤ (1:ℚ)/500000 := by decide +kernel
  have hg0 : Holds ((0:ℝ)/1) ((1:ℝ)/500000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq6 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox6 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (17:ℚ)/500000 ≤ ((results pq6 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq6 []).getD (qidx 1) zeroBox).hi ≤ (511:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((17:ℝ)/500000) ((511:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (17:ℝ)/500000 ≤ (((results pq6 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  constructor
  · have ht : Holds ((14:ℝ)/25) ((57:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((119:ℝ)/6250000) ((29127:ℝ)/100000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((143:ℝ)/100) ((36:ℝ)/25) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((499999:ℝ)/500000) ((1:ℝ)/1) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((17:ℝ)/500000) ((511:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((2431:ℝ)/50000000) ((4599:ℝ)/6250000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox7 (x : ℝ) (hl : ((7:ℝ)/100)≤x) (hu : x≤((2:ℝ)/25)) :
    Holds (-88/65536:ℝ) (-10/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-65749/65536:ℝ) (-65562/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
  have hq0 := rawBox7 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (1:ℚ)/1000000 ≤ ((results pq7 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq7 []).getD (qidx 0) zeroBox).hi ≤ (3:ℚ)/250000 := by decide +kernel
  have hg0 : Holds ((1:ℝ)/1000000) ((3:ℝ)/250000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (1:ℝ)/1000000 ≤ (((results pq7 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox7 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (9:ℚ)/31250 ≤ ((results pq7 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq7 []).getD (qidx 1) zeroBox).hi ≤ (2269:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((9:ℝ)/31250) ((2269:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (9:ℝ)/31250 ≤ (((results pq7 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  constructor
  · have ht : Holds ((57:ℝ)/100) ((29:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((513:ℝ)/3125000) ((65801:ℝ)/50000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((71:ℝ)/50) ((143:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((249997:ℝ)/250000) ((999999:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((9:ℝ)/31250) ((2269:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((639:ℝ)/1562500) ((324467:ℝ)/100000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

end EHReflect.Resolution.ABudget
