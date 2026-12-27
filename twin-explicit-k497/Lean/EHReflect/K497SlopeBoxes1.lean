import EHReflect.K497K1Integer
import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem slopeBox8 (x : ℝ) (hl : ((2:ℝ)/25)≤x) (hu : x≤((9:ℝ)/100)) :
    Holds (-277/65536:ℝ) (-53/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-66193/65536:ℝ) (-65660/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((29:ℝ)/50) ((59:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((39933:ℝ)/50000000) ((416717:ℝ)/100000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((141:ℝ)/100) ((71:ℝ)/50) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((199991:ℝ)/200000) ((999989:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((1377:ℝ)/1000000) ((7063:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((194157:ℝ)/100000000) ((501473:ℝ)/50000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox9 (x : ℝ) (hl : ((9:ℝ)/100)≤x) (hu : x≤((1:ℝ)/10)) :
    Holds (-686/65536:ℝ) (-178/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-67123/65536:ℝ) (-65943/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((59:ℝ)/100) ((3:ℝ)/5) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((267683:ℝ)/100000000) ((25797:ℝ)/2500000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((7:ℝ)/5) ((141:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((499931:ℝ)/500000) ((249989:ℝ)/250000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((4537:ℝ)/1000000) ((8599:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((31759:ℝ)/5000000) ((1212459:ℝ)/50000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox10 (x : ℝ) (hl : ((1:ℝ)/10)≤x) (hu : x≤((11:ℝ)/100)) :
    Holds (-1426/65536:ℝ) (-463/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-68748/65536:ℝ) (-66566/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((3:ℝ)/5) ((61:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((34671:ℝ)/5000000) ((267607:ℝ)/12500000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((139:ℝ)/100) ((7:ℝ)/5) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((999653:ℝ)/1000000) ((999863:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((11557:ℝ)/1000000) ((4387:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((1606423:ℝ)/100000000) ((30709:ℝ)/625000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox11 (x : ℝ) (hl : ((11:ℝ)/100)≤x) (hu : x≤((3:ℝ)/25)) :
    Holds (-2602/65536:ℝ) (-1000/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-71237/65536:ℝ) (-67699/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((61:ℝ)/100) ((31:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((746091:ℝ)/50000000) ((486917:ℝ)/12500000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((69:ℝ)/50) ((139:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((999251:ℝ)/1000000) ((499827:ℝ)/500000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((12231:ℝ)/500000) ((15707:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((843939:ℝ)/25000000) ((2183273:ℝ)/25000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox12 (x : ℝ) (hl : ((3:ℝ)/25)≤x) (hu : x≤((13:ℝ)/100)) :
    Holds (-4298/65536:ℝ) (-1882/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-74695/65536:ℝ) (-69493/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((31:ℝ)/50) ((63:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((11191:ℝ)/400000) ((400869:ℝ)/6250000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((137:ℝ)/100) ((69:ℝ)/50) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((6241:ℝ)/6250) ((999253:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((361:ℝ)/8000) ((6363:ℝ)/62500) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((49457:ℝ)/800000) ((439047:ℝ)/3125000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox13 (x : ℝ) (hl : ((13:ℝ)/100)≤x) (hu : x≤((7:ℝ)/50)) :
    Holds (-6570/65536:ℝ) (-3189/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-79150/65536:ℝ) (-72051/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((63:ℝ)/100) ((16:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((59031:ℝ)/1250000) ((76337:ℝ)/781250) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((34:ℝ)/25) ((137:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((39899:ℝ)/40000) ((249641:ℝ)/250000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((937:ℝ)/12500) ((76337:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((15929:ℝ)/156250) ((10458169:ℝ)/50000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox14 (x : ℝ) (hl : ((7:ℝ)/50)≤x) (hu : x≤((3:ℝ)/20)) :
    Holds (-9443/65536:ℝ) (-4978/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-84563/65536:ℝ) (-75418/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((16:ℝ)/25) ((13:ℝ)/20) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((114753:ℝ)/1562500) ((2799147:ℝ)/20000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((27:ℝ)/20) ((34:ℝ)/25) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((995883:ℝ)/1000000) ((498741:ℝ)/500000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((114753:ℝ)/1000000) ((215319:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((3098331:ℝ)/20000000) ((3660423:ℝ)/12500000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

end EHReflect.Resolution.ABudget
