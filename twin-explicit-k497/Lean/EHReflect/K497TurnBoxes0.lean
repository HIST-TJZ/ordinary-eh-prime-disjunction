import EHReflect.K497TurnPoly
import EHReflect.ABudgetCurvatureBoxes
import EHReflect.RadiusSharpProfileJet
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem turnBoxTail (x : ℝ) (hl : ((0:ℝ)/1)≤x) (hu : x≤((1:ℝ)/50)) :
    |turnPoly x|≤((1:ℝ)/10) ∧ |turnPoly (1-x)|≤((1:ℝ)/10) := by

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
  have hq2 := rawBoxTail x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-1:ℚ)/1000000 ≤ ((results tailPQ []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results tailPQ []).getD (qidx 2) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((-1:ℝ)/1000000) ((1:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_tail 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-1:ℝ)/1000000 ≤ (((results tailPQ []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((1:ℝ)/2) ((13:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((-13:ℝ)/25000000) ((13:ℝ)/25000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((37:ℝ)/25) ((3:ℝ)/2) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((-3:ℝ)/2000000) ((3:ℝ)/2000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox2 (x : ℝ) (hl : ((1:ℝ)/50)≤x) (hu : x≤((3:ℝ)/100)) :
    |turnPoly x|≤((1:ℝ)/10) ∧ |turnPoly (1-x)|≤((1:ℝ)/10) := by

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
  have hq2 := rawBox2 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (0:ℚ)/1 ≤ ((results pq2 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq2 []).getD (qidx 2) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq2 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((13:ℝ)/25) ((53:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((0:ℝ)/1) ((53:ℝ)/100000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((147:ℝ)/100) ((37:ℝ)/25) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((0:ℝ)/1) ((37:ℝ)/25000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox3 (x : ℝ) (hl : ((3:ℝ)/100)≤x) (hu : x≤((1:ℝ)/25)) :
    |turnPoly x|≤((1:ℝ)/10) ∧ |turnPoly (1-x)|≤((1:ℝ)/10) := by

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
  have hq2 := rawBox3 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (0:ℚ)/1 ≤ ((results pq3 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq3 []).getD (qidx 2) zeroBox).hi ≤ (23:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((0:ℝ)/1) ((23:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq3 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((53:ℝ)/100) ((27:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((0:ℝ)/1) ((621:ℝ)/25000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((73:ℝ)/50) ((147:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((0:ℝ)/1) ((3381:ℝ)/50000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox4 (x : ℝ) (hl : ((1:ℝ)/25)≤x) (hu : x≤((1:ℝ)/20)) :
    |turnPoly x|≤((1:ℝ)/10) ∧ |turnPoly (1-x)|≤((1:ℝ)/10) := by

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
  have hq2 := rawBox4 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1:ℚ)/200000 ≤ ((results pq4 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq4 []).getD (qidx 2) zeroBox).hi ≤ (2131:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((1:ℝ)/200000) ((2131:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1:ℝ)/200000 ≤ (((results pq4 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((27:ℝ)/50) ((11:ℝ)/20) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((27:ℝ)/10000000) ((23441:ℝ)/20000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((29:ℝ)/20) ((73:ℝ)/50) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((29:ℝ)/4000000) ((155563:ℝ)/50000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox5 (x : ℝ) (hl : ((1:ℝ)/20)≤x) (hu : x≤((3:ℝ)/50)) :
    |turnPoly x|≤((1:ℝ)/10) ∧ |turnPoly (1-x)|≤((1:ℝ)/10) := by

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
  have hq2 := rawBox5 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (101:ℚ)/250000 ≤ ((results pq5 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq5 []).getD (qidx 2) zeroBox).hi ≤ (24261:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((101:ℝ)/250000) ((24261:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (101:ℝ)/250000 ≤ (((results pq5 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((11:ℝ)/20) ((14:ℝ)/25) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((1111:ℝ)/5000000) ((169827:ℝ)/12500000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((36:ℝ)/25) ((29:ℝ)/20) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((909:ℝ)/1562500) ((703569:ℝ)/20000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox6 (x : ℝ) (hl : ((3:ℝ)/50)≤x) (hu : x≤((7:ℝ)/100)) :
    |turnPoly x|≤((1:ℝ)/10) ∧ |turnPoly (1-x)|≤((1:ℝ)/5) := by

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
  have hq2 := rawBox6 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (6073:ℚ)/1000000 ≤ ((results pq6 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq6 []).getD (qidx 2) zeroBox).hi ≤ (2511:ℚ)/20000 := by decide +kernel
  have hg2 : Holds ((6073:ℝ)/1000000) ((2511:ℝ)/20000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (6073:ℝ)/1000000 ≤ (((results pq6 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((14:ℝ)/25) ((57:ℝ)/100) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((42511:ℝ)/12500000) ((143127:ℝ)/2000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((143:ℝ)/100) ((36:ℝ)/25) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((868439:ℝ)/100000000) ((22599:ℝ)/125000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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

theorem turnBox7 (x : ℝ) (hl : ((7:ℝ)/100)≤x) (hu : x≤((2:ℝ)/25)) :
    |turnPoly x|≤((3:ℝ)/10) ∧ |turnPoly (1-x)|≤((3:ℝ)/5) := by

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
  have hq2 := rawBox7 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (7643:ℚ)/200000 ≤ ((results pq7 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq7 []).getD (qidx 2) zeroBox).hi ≤ (200621:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((7643:ℝ)/200000) ((200621:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (7643:ℝ)/200000 ≤ (((results pq7 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  have htL : Holds ((57:ℝ)/100) ((29:ℝ)/50) (x+1/2) := by constructor <;> linarith only [hl,hu]
  have hpL : Holds ((435651:ℝ)/20000000) ((5818009:ℝ)/25000000) ((x+1/2)*D 2 Real.smoothTransition x) :=
    Interval.mul htL hg2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htR : Holds ((71:ℝ)/50) ((143:ℝ)/100) (3/2-x) := by constructor <;> linarith only [hl,hu]
  have hpR : Holds ((542653:ℝ)/10000000) ((28688803:ℝ)/50000000) ((3/2-x)*D 2 Real.smoothTransition x) :=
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
