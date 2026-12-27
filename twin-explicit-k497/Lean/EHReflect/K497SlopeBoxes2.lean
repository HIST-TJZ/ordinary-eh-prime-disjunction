import EHReflect.K497K1Integer
import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem slopeBox15 (x : ℝ) (hl : ((3:ℝ)/20)≤x) (hu : x≤((4:ℝ)/25)) :
    Holds (-12915/65536:ℝ) (-7282/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-90837/65536:ℝ) (-79579/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((13:ℝ)/20) ((33:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((1070147:ℝ)/10000000) ((9537099:ℝ)/50000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((67:ℝ)/50) ((27:ℝ)/20) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((993677:ℝ)/1000000) ((995899:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((82319:ℝ)/500000) ((289003:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((5515373:ℝ)/25000000) ((7803081:ℝ)/20000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox16 (x : ℝ) (hl : ((4:ℝ)/25)≤x) (hu : x≤((17:ℝ)/100)) :
    Holds (-16963/65536:ℝ) (-10107/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-97837/65536:ℝ) (-84468/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((33:ℝ)/50) ((67:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((3698541:ℝ)/25000000) ((6239509:ℝ)/25000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((133:ℝ)/100) ((67:ℝ)/50) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((990757:ℝ)/1000000) ((99371:ℝ)/100000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((112077:ℝ)/500000) ((93127:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((14906241:ℝ)/50000000) ((6239509:ℝ)/12500000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox17 (x : ℝ) (hl : ((17:ℝ)/100)≤x) (hu : x≤((9:ℝ)/50)) :
    Holds (-21541/65536:ℝ) (-13439/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-105403/65536:ℝ) (-89977/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((67:ℝ)/100) ((17:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((19588321:ℝ)/100000000) ((246653:ℝ)/781250) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((33:ℝ)/25) ((133:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((493517:ℝ)/500000) ((990817:ℝ)/1000000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((292363:ℝ)/1000000) ((14509:ℝ)/31250) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((9647979:ℝ)/25000000) ((1929697:ℝ)/3125000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox18 (x : ℝ) (hl : ((9:ℝ)/50)≤x) (hu : x≤((19:ℝ)/100)) :
    Holds (-26593/65536:ℝ) (-17241/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-113363/65536:ℝ) (-95977/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((17:ℝ)/25) ((69:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((1251149:ℝ)/5000000) ((9704919:ℝ)/25000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((131:ℝ)/100) ((33:ℝ)/25) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((982433:ℝ)/1000000) ((493569:ℝ)/500000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((73597:ℝ)/200000) ((140651:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((9641207:ℝ)/20000000) ((4641483:ℝ)/6250000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox19 (x : ℝ) (hl : ((19:ℝ)/100)≤x) (hu : x≤((1:ℝ)/5)) :
    Holds (-32051/65536:ℝ) (-21467/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-121544/65536:ℝ) (-102320/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((69:ℝ)/100) ((7:ℝ)/10) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((7754289:ℝ)/25000000) ((2329761:ℝ)/5000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((13:ℝ)/10) ((131:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((976899:ℝ)/1000000) ((245651:ℝ)/250000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((112381:ℝ)/250000) ((332823:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((1460953:ℝ)/2500000) ((43599813:ℝ)/50000000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox20 (x : ℝ) (hl : ((1:ℝ)/5)≤x) (hu : x≤((21:ℝ)/100)) :
    Holds (-37845/65536:ℝ) (-26057/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-129779/65536:ℝ) (-108858/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((7:ℝ)/10) ((71:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((3747737:ℝ)/10000000) ((2739251:ℝ)/5000000) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((129:ℝ)/100) ((13:ℝ)/10) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((970391:ℝ)/1000000) ((244291:ℝ)/250000) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((535391:ℝ)/1000000) ((38581:ℝ)/50000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((69065439:ℝ)/100000000) ((501553:ℝ)/500000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

theorem slopeBox21 (x : ℝ) (hl : ((21:ℝ)/100)≤x) (hu : x≤((11:ℝ)/50)) :
    Holds (-43901/65536:ℝ) (-30949/65536:ℝ) (-deriv Four.turn (x+1/2)) ∧
    Holds (-137919/65536:ℝ) (-115448/65536:ℝ) (-deriv Four.turn (1-x+1/2)) := by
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
  constructor
  · have ht : Holds ((71:ℝ)/100) ((18:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf := hg0
    have hd := hg1
    have hp : Holds ((8860729:ℝ)/20000000) ((988677:ℝ)/1562500) ((x+1/2)*D 1 Real.smoothTransition (x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (x+1/2)).deriv,show x+1/2-1/2=x by ring]
    change Holds _ _ (-(Real.smoothTransition (x)+(x+1/2)*D 1 Real.smoothTransition (x)))
    change Holds _ _ (Real.smoothTransition (x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]
  · have ht : Holds ((32:ℝ)/25) ((129:ℝ)/100) (1-x+1/2) := by constructor <;> linarith only [hl,hu]
    have hf : Holds ((192577:ℝ)/200000) ((30337:ℝ)/31250) (Real.smoothTransition (1-x)) := by
      have hs := transition_sym x
      change Holds _ _ (Real.smoothTransition x) at hg0
      constructor <;> linarith only [hs,hg0.1,hg0.2]
    have hd : Holds ((124799:ℝ)/200000) ((109853:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
      rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
      norm_num
      exact (by norm_num at hg1 ⊢; exact hg1)
    have hp : Holds ((124799:ℝ)/156250) ((14171037:ℝ)/12500000) ((1-x+1/2)*D 1 Real.smoothTransition (1-x)) :=
      Interval.mul ht hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(Sharp.turn_d (1-x+1/2)).deriv,show 1-x+1/2-1/2=1-x by ring]
    change Holds _ _ (-(Real.smoothTransition (1-x)+(1-x+1/2)*D 1 Real.smoothTransition (1-x)))
    change Holds _ _ (Real.smoothTransition (1-x)) at hf
    constructor <;> linarith only [hf.1,hf.2,hp.1,hp.2]

end EHReflect.Resolution.ABudget
