import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem energyBox8 (x : ℝ) (hl : (2:ℝ)/25 ≤ x) (hu : x ≤ (9:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤47 ∧ |curvaturePoly j (1-x)|≤23 := by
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
  have hq2 := rawBox8 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (141301:ℚ)/1000000 ≤ ((results pq8 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq8 []).getD (qidx 2) zeroBox).hi ≤ (187407:ℚ)/200000 := by decide +kernel
  have hg2 : Holds ((141301:ℝ)/1000000) ((187407:ℝ)/200000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (141301:ℝ)/1000000 ≤ (((results pq8 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((291:ℝ)/200) ((73:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((291:ℝ)/200) ((73:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((84681:ℝ)/40000) ((5329:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24642171:ℝ)/8000000) ((389017:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((11:ℝ)/1000000) ((9:ℝ)/200000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((400707:ℝ)/200000000) ((515599:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((11965509981:ℝ)/40000000000) ((998691903:ℝ)/500000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤47
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((26:ℝ)/25) ((209:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((199991:ℝ)/200000) ((999989:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1377:ℝ)/1000000) ((7063:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-187407:ℝ)/200000) ((-141301:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((26:ℝ)/25) ((209:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((676:ℝ)/625) ((43681:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((17576:ℝ)/15625) ((9129329:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((199991:ℝ)/200000) ((999989:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((17901:ℝ)/12500000) ((1476167:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-8186125167:ℝ)/8000000000) ((-23879869:ℝ)/156250000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤23
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((291:ℝ)/200) ((73:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((291:ℝ)/200) ((73:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((84681:ℝ)/40000) ((5329:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24642171:ℝ)/8000000) ((389017:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((3201:ℝ)/200000000) ((657:ℝ)/10000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((116605737:ℝ)/40000000000) ((37638727:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((3481963404471:ℝ)/8000000000000) ((72904508919:ℝ)/25000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤47
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((26:ℝ)/25) ((209:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((199991:ℝ)/200000) ((999989:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1377:ℝ)/1000000) ((7063:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-187407:ℝ)/200000) ((-141301:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((26:ℝ)/25) ((209:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((676:ℝ)/625) ((43681:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((17576:ℝ)/15625) ((9129329:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((2599883:ℝ)/2500000) ((208997701:ℝ)/200000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((232713:ℝ)/156250000) ((308518903:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-1710900159903:ℝ)/1600000000000) ((-310438297:ℝ)/1953125000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤23
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox9 (x : ℝ) (hl : (9:ℝ)/100 ≤ x) (hu : x ≤ (1:ℝ)/10) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤87 ∧ |curvaturePoly j (1-x)|≤24 := by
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
  have hq2 := rawBox9 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (369339:ℚ)/1000000 ≤ ((results pq9 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq9 []).getD (qidx 2) zeroBox).hi ≤ (883259:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((369339:ℝ)/1000000) ((883259:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (369339:ℝ)/1000000 ≤ (((results pq9 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((29:ℝ)/20) ((291:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((29:ℝ)/20) ((291:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((841:ℝ)/400) ((84681:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24389:ℝ)/8000) ((24642171:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((11:ℝ)/250000) ((69:ℝ)/500000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((131573:ℝ)/20000000) ((2502309:ℝ)/100000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((310614099:ℝ)/400000000) ((74795255379:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤87
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((209:ℝ)/200) ((21:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((499931:ℝ)/500000) ((249989:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((4537:ℝ)/1000000) ((8599:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-883259:ℝ)/500000) ((-369339:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((209:ℝ)/200) ((21:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((43681:ℝ)/40000) ((441:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9129329:ℝ)/8000000) ((9261:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((499931:ℝ)/500000) ((249989:ℝ)/250000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((948233:ℝ)/200000000) ((180579:ℝ)/10000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-389517219:ℝ)/200000000) ((-16133096859:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤24
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((29:ℝ)/20) ((291:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((29:ℝ)/20) ((291:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((841:ℝ)/400) ((84681:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24389:ℝ)/8000) ((24642171:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((319:ℝ)/5000000) ((20079:ℝ)/100000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3815617:ℝ)/400000000) ((728171919:ℝ)/20000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((9007808871:ℝ)/8000000000) ((21765419315289:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤87
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((209:ℝ)/200) ((21:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((499931:ℝ)/500000) ((249989:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((4537:ℝ)/1000000) ((8599:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-883259:ℝ)/500000) ((-369339:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((209:ℝ)/200) ((21:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((43681:ℝ)/40000) ((441:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9129329:ℝ)/8000000) ((9261:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((104485579:ℝ)/100000000) ((5249769:ℝ)/5000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((198180697:ℝ)/40000000000) ((3792159:ℝ)/200000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-8179861599:ℝ)/4000000000) ((-3371817243531:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤24
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox10 (x : ℝ) (hl : (1:ℝ)/10 ≤ x) (hu : x ≤ (11:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤139 ∧ |curvaturePoly j (1-x)|≤45 := by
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
  have hq2 := rawBox10 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (761323:ℚ)/1000000 ≤ ((results pq10 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq10 []).getD (qidx 2) zeroBox).hi ≤ (715393:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((761323:ℝ)/1000000) ((715393:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (761323:ℝ)/1000000 ≤ (((results pq10 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((289:ℝ)/200) ((29:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((289:ℝ)/200) ((29:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((83521:ℝ)/40000) ((841:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24137569:ℝ)/8000000) ((24389:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((137:ℝ)/1000000) ((347:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3339973:ℝ)/200000000) ((127223:ℝ)/2500000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((63586458283:ℝ)/40000000000) ((601645513:ℝ)/100000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤139
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((21:ℝ)/20) ((211:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999653:ℝ)/1000000) ((999863:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((11557:ℝ)/1000000) ((4387:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-715393:ℝ)/250000) ((-761323:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((21:ℝ)/20) ((211:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((441:ℝ)/400) ((44521:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9261:ℝ)/8000) ((9393931:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((999653:ℝ)/1000000) ((999863:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((242697:ℝ)/20000000) ((925657:ℝ)/25000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-31850011753:ℝ)/10000000000) ((-335743443:ℝ)/400000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤45
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((289:ℝ)/200) ((29:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((289:ℝ)/200) ((29:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((83521:ℝ)/40000) ((841:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24137569:ℝ)/8000000) ((24389:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((39593:ℝ)/200000000) ((10063:ℝ)/20000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((965252197:ℝ)/40000000000) ((3689467:ℝ)/50000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((18376486443787:ℝ)/8000000000000) ((17447719877:ℝ)/2000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤139
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((21:ℝ)/20) ((211:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999653:ℝ)/1000000) ((999863:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((11557:ℝ)/1000000) ((4387:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-715393:ℝ)/250000) ((-761323:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((21:ℝ)/20) ((211:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((441:ℝ)/400) ((44521:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9261:ℝ)/8000) ((9393931:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((20992713:ℝ)/20000000) ((210971093:ℝ)/200000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((5096637:ℝ)/400000000) ((195313627:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-6720352479883:ℝ)/2000000000000) ((-7050612303:ℝ)/8000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤45
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox11 (x : ℝ) (hl : (11:ℝ)/100 ≤ x) (hu : x ≤ (3:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤198 ∧ |curvaturePoly j (1-x)|≤69 := by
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
  have hq2 := rawBox11 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (662667:ℚ)/500000 ≤ ((results pq11 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq11 []).getD (qidx 2) zeroBox).hi ≤ (4149349:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((662667:ℝ)/500000) ((4149349:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (662667:ℝ)/500000 ≤ (((results pq11 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((36:ℝ)/25) ((289:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((36:ℝ)/25) ((289:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((1296:ℝ)/625) ((83521:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((46656:ℝ)/15625) ((24137569:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((173:ℝ)/500000) ((749:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((110079:ℝ)/3125000) ((4539323:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((53676027:ℝ)/19531250) ((346557777829:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤198
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((211:ℝ)/200) ((53:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999251:ℝ)/1000000) ((499827:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((12231:ℝ)/500000) ((15707:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-4149349:ℝ)/1000000) ((-662667:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((211:ℝ)/200) ((53:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((44521:ℝ)/40000) ((2809:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9393931:ℝ)/8000000) ((148877:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((999251:ℝ)/1000000) ((499827:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((2580741:ℝ)/100000000) ((832471:ℝ)/12500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-11655521341:ℝ)/2500000000) ((-29502597507:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤69
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((36:ℝ)/25) ((289:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((36:ℝ)/25) ((289:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((1296:ℝ)/625) ((83521:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((46656:ℝ)/15625) ((24137569:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((1557:ℝ)/3125000) ((216461:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((990711:ℝ)/19531250) ((1311864347:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((966168486:ℝ)/244140625) ((100155197792581:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤198
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((211:ℝ)/200) ((53:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999251:ℝ)/1000000) ((499827:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((12231:ℝ)/500000) ((15707:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-4149349:ℝ)/1000000) ((-662667:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((211:ℝ)/200) ((53:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((44521:ℝ)/40000) ((2809:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9393931:ℝ)/8000000) ((148877:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((210841961:ℝ)/200000000) ((26490831:ℝ)/25000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((544536351:ℝ)/20000000000) ((44120963:ℝ)/625000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-617742631073:ℝ)/125000000000) ((-6225048073977:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤69
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox12 (x : ℝ) (hl : (3:ℝ)/25 ≤ x) (hu : x ≤ (13:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤261 ∧ |curvaturePoly j (1-x)|≤96 := by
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
  have hq2 := rawBox12 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (509433:ℚ)/250000 ≤ ((results pq12 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq12 []).getD (qidx 2) zeroBox).hi ≤ (5537721:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((509433:ℝ)/250000) ((5537721:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (509433:ℝ)/250000 ≤ (((results pq12 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((287:ℝ)/200) ((36:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((287:ℝ)/200) ((36:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((82369:ℝ)/40000) ((1296:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((23639903:ℝ)/8000000) ((46656:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((747:ℝ)/1000000) ((9:ℝ)/6250) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((103607:ℝ)/1600000) ((57267:ℝ)/390625) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((41961486777:ℝ)/10000000000) ((448555401:ℝ)/39062500) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤261
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((53:ℝ)/50) ((213:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((6241:ℝ)/6250) ((999253:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((361:ℝ)/8000) ((6363:ℝ)/62500) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-5537721:ℝ)/1000000) ((-509433:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((53:ℝ)/50) ((213:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((2809:ℝ)/2500) ((45369:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((148877:ℝ)/125000) ((9663597:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((6241:ℝ)/6250) ((999253:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((19133:ℝ)/400000) ((1355319:ℝ)/12500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-251240864049:ℝ)/40000000000) ((-1430997297:ℝ)/625000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤96
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((287:ℝ)/200) ((36:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((287:ℝ)/200) ((36:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((82369:ℝ)/40000) ((1296:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((23639903:ℝ)/8000000) ((46656:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((214389:ℝ)/200000000) ((162:ℝ)/78125) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((29735209:ℝ)/320000000) ((2061612:ℝ)/9765625) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((12042946704999:ℝ)/2000000000000) ((4036998609:ℝ)/244140625) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤261
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((53:ℝ)/50) ((213:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((6241:ℝ)/6250) ((999253:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((361:ℝ)/8000) ((6363:ℝ)/62500) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-5537721:ℝ)/1000000) ((-509433:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((53:ℝ)/50) ((213:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((2809:ℝ)/2500) ((45369:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((148877:ℝ)/125000) ((9663597:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((330773:ℝ)/312500) ((212840889:ℝ)/200000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1014049:ℝ)/20000000) ((288682947:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-53514304042437:ℝ)/8000000000000) ((-75842856741:ℝ)/31250000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤96
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox13 (x : ℝ) (hl : (13:ℝ)/100 ≤ x) (hu : x ≤ (7:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤321 ∧ |curvaturePoly j (1-x)|≤125 := by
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
  have hq2 := rawBox13 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (285253:ℚ)/100000 ≤ ((results pq13 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq13 []).getD (qidx 2) zeroBox).hi ≤ (6935179:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((285253:ℝ)/100000) ((6935179:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (285253:ℝ)/100000 ≤ (((results pq13 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((143:ℝ)/100) ((287:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((143:ℝ)/100) ((287:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((20449:ℝ)/10000) ((82369:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2924207:ℝ)/1000000) ((23639903:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((359:ℝ)/250000) ((101:ℝ)/40000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((133991:ℝ)/1250000) ((21908719:ℝ)/100000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((5833138597:ℝ)/1000000000) ((571243759051:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤321
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((213:ℝ)/200) ((107:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((39899:ℝ)/40000) ((249641:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((937:ℝ)/12500) ((76337:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-6935179:ℝ)/1000000) ((-285253:ℝ)/100000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((213:ℝ)/200) ((107:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((45369:ℝ)/40000) ((11449:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9663597:ℝ)/8000000) ((1225043:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((39899:ℝ)/40000) ((249641:ℝ)/250000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((199581:ℝ)/2500000) ((8168059:ℝ)/50000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-79400864371:ℝ)/10000000000) ((-12941643357:ℝ)/4000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤125
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((143:ℝ)/100) ((287:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((143:ℝ)/100) ((287:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((20449:ℝ)/10000) ((82369:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2924207:ℝ)/1000000) ((23639903:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((51337:ℝ)/25000000) ((28987:ℝ)/8000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((19160713:ℝ)/125000000) ((6287802353:ℝ)/20000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((834138819371:ℝ)/100000000000) ((163946958847637:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤321
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((213:ℝ)/200) ((107:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((39899:ℝ)/40000) ((249641:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((937:ℝ)/12500) ((76337:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-6935179:ℝ)/1000000) ((-285253:ℝ)/100000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((213:ℝ)/200) ((107:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((45369:ℝ)/40000) ((11449:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9663597:ℝ)/8000000) ((1225043:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((8498487:ℝ)/8000000) ((26711587:ℝ)/25000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((42510753:ℝ)/500000000) ((873982313:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-8495892487697:ℝ)/1000000000000) ((-2756570035041:ℝ)/800000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤125
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox14 (x : ℝ) (hl : (7:ℝ)/50 ≤ x) (hu : x ≤ (3:ℝ)/20) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤376 ∧ |curvaturePoly j (1-x)|≤153 := by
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
  have hq2 := rawBox14 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1856787:ℚ)/500000 ≤ ((results pq14 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq14 []).getD (qidx 2) zeroBox).hi ≤ (8263521:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((1856787:ℝ)/500000) ((8263521:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1856787:ℝ)/500000 ≤ (((results pq14 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((57:ℝ)/40) ((143:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((57:ℝ)/40) ((143:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((3249:ℝ)/1600) ((20449:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((185193:ℝ)/64000) ((2924207:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((1259:ℝ)/500000) ((4117:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((6540921:ℝ)/40000000) ((30790617:ℝ)/100000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((6032700963:ℝ)/800000000) ((168980740929:ℝ)/10000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤376
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((107:ℝ)/100) ((43:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((995883:ℝ)/1000000) ((498741:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((114753:ℝ)/1000000) ((215319:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-8263521:ℝ)/1000000) ((-1856787:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((107:ℝ)/100) ((43:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((11449:ℝ)/10000) ((1849:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1225043:ℝ)/1000000) ((79507:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((995883:ℝ)/1000000) ((498741:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((12278571:ℝ)/100000000) ((9258717:ℝ)/40000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-15279250329:ℝ)/1600000000) ((-21258354363:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤153
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((57:ℝ)/40) ((143:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((57:ℝ)/40) ((143:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((3249:ℝ)/1600) ((20449:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((185193:ℝ)/64000) ((2924207:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((71763:ℝ)/20000000) ((588731:ℝ)/100000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((372832497:ℝ)/1600000000) ((4403058231:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((343863954891:ℝ)/32000000000) ((24164245952847:ℝ)/1000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤376
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((107:ℝ)/100) ((43:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((995883:ℝ)/1000000) ((498741:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((114753:ℝ)/1000000) ((215319:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-8263521:ℝ)/1000000) ((-1856787:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((107:ℝ)/100) ((43:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((11449:ℝ)/10000) ((1849:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1225043:ℝ)/1000000) ((79507:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((106559481:ℝ)/100000000) ((21445863:ℝ)/20000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1313807097:ℝ)/10000000000) ((398124831:ℝ)/1600000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-657007764147:ℝ)/64000000000) ((-2274643916841:ℝ)/500000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤153
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

end EHReflect.Resolution.ABudget
