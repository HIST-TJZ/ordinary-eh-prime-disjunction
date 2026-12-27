import EHReflect.K497K1Integer
import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem slopeBox22 (x : ℝ) (hl : ((11:ℝ)/50)≤x) (hu : x≤((23:ℝ)/100)) :
    Holds (-50148/65536:ℝ) (-36077/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-145827/65536:ℝ) (-121957/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((18:ℝ)/25) ((73:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((3212181:ℝ)/6250000) ((35977977:ℝ)/50000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((127:ℝ)/100) ((32:ℝ)/25) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((477187:ℝ)/500000) ((963447:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((356909:ℝ)/500000) ((492849:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((45327443:ℝ)/50000000) ((492849:ℝ)/390625) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox23 (x : ℝ) (hl : ((23:ℝ)/100)≤x) (hu : x≤((6:ℝ)/25)) :
    Holds (-56517/65536:ℝ) (-41378/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-153390/65536:ℝ) (-128269/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((73:ℝ)/100) ((37:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((5865331:ℝ)/10000000) ((5045209:ℝ)/6250000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((63:ℝ)/50) ((127:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((29527:ℝ)/31250) ((238787:ℝ)/250000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((80347:ℝ)/100000) ((136357:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((5061861:ℝ)/5000000) ((17317339:ℝ)/12500000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox24 (x : ℝ) (hl : ((6:ℝ)/25)≤x) (hu : x≤((1:ℝ)/4)) :
    Holds (-62945/65536:ℝ) (-46791/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-160512/65536:ℝ) (-134285/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((37:ℝ)/50) ((3:ℝ)/4) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((32993751:ℝ)/50000000) ((3579327:ℝ)/4000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((5:ℝ)/4) ((63:ℝ)/50) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((116797:ℝ)/125000) ((945901:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((891723:ℝ)/1000000) ((1193109:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((891723:ℝ)/800000) ((75165867:ℝ)/50000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox25 (x : ℝ) (hl : ((1:ℝ)/4)≤x) (hu : x≤((13:ℝ)/50)) :
    Holds (-69376/65536:ℝ) (-52259/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-167122/65536:ℝ) (-139924/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((3:ℝ)/4) ((19:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((366573:ℝ)/500000) ((1533623:ℝ)/1562500) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((31:ℝ)/25) ((5:ℝ)/4) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((922939:ℝ)/1000000) ((467863:ℝ)/500000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((122191:ℝ)/125000) ((80717:ℝ)/62500) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((3787921:ℝ)/3125000) ((80717:ℝ)/50000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox26 (x : ℝ) (hl : ((13:ℝ)/50)≤x) (hu : x≤((27:ℝ)/100)) :
    Holds (-75759/65536:ℝ) (-57734/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-173164/65536:ℝ) (-145124/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((19:ℝ)/25) ((77:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((20140513:ℝ)/25000000) ((106657551:ℝ)/100000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((123:ℝ)/100) ((31:ℝ)/25) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((14228:ℝ)/15625) ((57791:ℝ)/62500) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((1060027:ℝ)/1000000) ((1385163:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((130383321:ℝ)/100000000) ((42940053:ℝ)/25000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox27 (x : ℝ) (hl : ((27:ℝ)/100)≤x) (hu : x≤((7:ℝ)/25)) :
    Holds (-82053/65536:ℝ) (-63173/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-178602/65536:ℝ) (-149841/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((77:ℝ)/100) ((39:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((87667811:ℝ)/100000000) ((7183761:ℝ)/6250000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((61:ℝ)/50) ((123:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((448691:ℝ)/500000) ((228183:ℝ)/250000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((1138543:ℝ)/1000000) ((184199:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((69451123:ℝ)/50000000) ((22656477:ℝ)/12500000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox28 (x : ℝ) (hl : ((7:ℝ)/25)≤x) (hu : x≤((29:ℝ)/100)) :
    Holds (-88222/65536:ℝ) (-68538/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-183419/65536:ℝ) (-154047/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((39:ℝ)/50) ((79:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((1477827:ℝ)/1562500) ((2459033:ℝ)/2000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((121:ℝ)/100) ((61:ℝ)/50) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((5521:ℝ)/6250) ((899999:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((37893:ℝ)/31250) ((31127:ℝ)/20000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((4585053:ℝ)/3125000) ((1898747:ℝ)/1000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

end EHReflect.Resolution.ABudget
