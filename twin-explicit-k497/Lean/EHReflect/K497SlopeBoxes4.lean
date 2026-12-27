import EHReflect.K497K1Integer
import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem slopeBox29 (x : ℝ) (hl : ((29:ℝ)/100)≤x) (hu : x≤((3:ℝ)/10)) :
    Holds (-94239/65536:ℝ) (-73800/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-187608/65536:ℝ) (-157726/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((79:ℝ)/100) ((4:ℝ)/5) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((20252203:ℝ)/20000000) ((1633189:ℝ)/1250000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((6:ℝ)/5) ((121:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((43429:ℝ)/50000) ((886507:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((256357:ℝ)/200000) ((1633189:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((769071:ℝ)/500000) ((197615869:ℝ)/100000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox30 (x : ℝ) (hl : ((3:ℝ)/10)≤x) (hu : x≤((31:ℝ)/100)) :
    Holds (-100083/65536:ℝ) (-78935/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-191176/65536:ℝ) (-160877/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((4:ℝ)/5) ((81:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((84123:ℝ)/78125) ((34506081:ℝ)/25000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((119:ℝ)/100) ((6:ℝ)/5) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((8531:ℝ)/10000) ((218077:ℝ)/250000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((84123:ℝ)/62500) ((426001:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((10010637:ℝ)/6250000) ((1278003:ℝ)/625000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox31 (x : ℝ) (hl : ((31:ℝ)/100)≤x) (hu : x≤((8:ℝ)/25)) :
    Holds (-105739/65536:ℝ) (-83927/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-194140/65536:ℝ) (-163507/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((81:ℝ)/100) ((41:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((14226111:ℝ)/12500000) ((72521169:ℝ)/50000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((59:ℝ)/50) ((119:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((836977:ℝ)/1000000) ((857457:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((175631:ℝ)/125000) ((1768809:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((10362229:ℝ)/6250000) ((210488271:ℝ)/100000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox32 (x : ℝ) (hl : ((8:ℝ)/25)≤x) (hu : x≤((33:ℝ)/100)) :
    Holds (-111198/65536:ℝ) (-88762/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-196524/65536:ℝ) (-165632/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((41:ℝ)/50) ((83:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((11964169:ℝ)/10000000) ((151700843:ℝ)/100000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((117:ℝ)/100) ((59:ℝ)/50) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((820267:ℝ)/1000000) ((421003:ℝ)/500000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((291809:ℝ)/200000) ((1827721:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((34141653:ℝ)/20000000) ((107835539:ℝ)/50000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox33 (x : ℝ) (hl : ((33:ℝ)/100)≤x) (hu : x≤((17:ℝ)/50)) :
    Holds (-116455/65536:ℝ) (-93433/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-198358/65536:ℝ) (-167273/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((83:ℝ)/100) ((21:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((125169561:ℝ)/100000000) ((39499593:ℝ)/25000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((29:ℝ)/25) ((117:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((803027:ℝ)/1000000) ((826009:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((1508067:ℝ)/1000000) ((1880933:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((43733943:ℝ)/25000000) ((220069161:ℝ)/100000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox34 (x : ℝ) (hl : ((17:ℝ)/50)≤x) (hu : x≤((7:ℝ)/20)) :
    Holds (-121510/65536:ℝ) (-97918/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-199676/65536:ℝ) (-168430/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((21:ℝ)/25) ((17:ℝ)/20) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((1629537:ℝ)/1250000) ((128078:ℝ)/78125) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((23:ℝ)/20) ((29:ℝ)/25) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((78531:ℝ)/100000) ((809517:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((77597:ℝ)/50000) ((30136:ℝ)/15625) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((1784731:ℝ)/1000000) ((873944:ℝ)/390625) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox35 (x : ℝ) (hl : ((7:ℝ)/20)≤x) (hu : x≤((9:ℝ)/25)) :
    Holds (-126366/65536:ℝ) (-102213/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-200515/65536:ℝ) (-169131/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((17:ℝ)/20) ((43:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((27044569:ℝ)/20000000) ((10595931:ℝ)/6250000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((57:ℝ)/50) ((23:ℝ)/20) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((767167:ℝ)/1000000) ((396289:ℝ)/500000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((1590857:ℝ)/1000000) ((246417:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((90678849:ℝ)/50000000) ((5667591:ℝ)/2500000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

end EHReflect.Resolution.ABudget
