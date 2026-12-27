import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem energyBox36 (x : ℝ) (hl : (9:ℝ)/25 ≤ x) (hu : x ≤ (37:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤84 ∧ |curvaturePoly j (1-x)|≤245 := by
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
  have hq2 := rawBox36 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (533649:ℚ)/250000 ≤ ((results pq36 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq36 []).getD (qidx 2) zeroBox).hi ≤ (2443297:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((533649:ℝ)/250000) ((2443297:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (533649:ℝ)/250000 ≤ (((results pq36 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((263:ℝ)/200) ((33:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((263:ℝ)/200) ((33:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((69169:ℝ)/40000) ((1089:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((18191447:ℝ)/8000000) ((35937:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((224759:ℝ)/1000000) ((125677:ℝ)/500000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((42749861:ℝ)/20000000) ((33151107:ℝ)/12500000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((36911967681:ℝ)/10000000000) ((2660750433:ℝ)/312500000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤84
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((59:ℝ)/50) ((237:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((374323:ℝ)/500000) ((775241:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((162547:ℝ)/100000) ((1004579:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2443297:ℝ)/500000) ((-533649:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((59:ℝ)/50) ((237:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((3481:ℝ)/2500) ((56169:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((205379:ℝ)/125000) ((13312053:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((374323:ℝ)/500000) ((775241:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((9590273:ℝ)/5000000) ((238085223:ℝ)/100000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-137237549193:ℝ)/20000000000) ((-1857632169:ℝ)/625000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤245
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((263:ℝ)/200) ((33:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((263:ℝ)/200) ((33:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((69169:ℝ)/40000) ((1089:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((18191447:ℝ)/8000000) ((35937:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((59111617:ℝ)/200000000) ((4147341:ℝ)/12500000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((11243213443:ℝ)/4000000000) ((1093986531:ℝ)/312500000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((9707847500103:ℝ)/2000000000000) ((87804764289:ℝ)/7812500000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤84
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((59:ℝ)/50) ((237:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((374323:ℝ)/500000) ((775241:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((162547:ℝ)/100000) ((1004579:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2443297:ℝ)/500000) ((-533649:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((59:ℝ)/50) ((237:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((3481:ℝ)/2500) ((56169:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((205379:ℝ)/125000) ((13312053:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((22085057:ℝ)/25000000) ((183732117:ℝ)/200000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((565826107:ℝ)/250000000) ((56426197851:ℝ)/20000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-32525299158741:ℝ)/4000000000000) ((-109600297971:ℝ)/31250000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤245
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox37 (x : ℝ) (hl : (37:ℝ)/100 ≤ x) (hu : x ≤ (19:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤99 ∧ |curvaturePoly j (1-x)|≤237 := by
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
  have hq2 := rawBox37 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1768957:ℚ)/1000000 ≤ ((results pq37 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq37 []).getD (qidx 2) zeroBox).hi ≤ (440823:ℚ)/100000 := by decide +kernel
  have hg2 : Holds ((1768957:ℝ)/1000000) ((440823:ℝ)/100000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1768957:ℝ)/1000000 ≤ (((results pq37 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((131:ℝ)/100) ((263:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((131:ℝ)/100) ((263:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((17161:ℝ)/10000) ((69169:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2248091:ℝ)/1000000) ((18191447:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((242453:ℝ)/1000000) ((270207:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((216943467:ℝ)/100000000) ((13429569:ℝ)/5000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((30357071077:ℝ)/10000000000) ((30491286087:ℝ)/4000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤99
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((237:ℝ)/200) ((119:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((729793:ℝ)/1000000) ((757547:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1656057:ℝ)/1000000) ((51063:ℝ)/25000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-440823:ℝ)/100000) ((-1768957:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((237:ℝ)/200) ((119:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((56169:ℝ)/40000) ((14161:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((13312053:ℝ)/8000000) ((1685159:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((729793:ℝ)/1000000) ((757547:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((392485509:ℝ)/200000000) ((6076497:ℝ)/2500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-6242494503:ℝ)/1000000000) ((-99360545733:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤237
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((131:ℝ)/100) ((263:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((131:ℝ)/100) ((263:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((17161:ℝ)/10000) ((69169:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2248091:ℝ)/1000000) ((18191447:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((31761343:ℝ)/100000000) ((71064441:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((28419594177:ℝ)/10000000000) ((3531976647:ℝ)/1000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((3976776311087:ℝ)/1000000000000) ((8019208240881:ℝ)/800000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤99
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((237:ℝ)/200) ((119:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((729793:ℝ)/1000000) ((757547:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1656057:ℝ)/1000000) ((51063:ℝ)/25000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-440823:ℝ)/100000) ((-1768957:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((237:ℝ)/200) ((119:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((56169:ℝ)/40000) ((14161:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((13312053:ℝ)/8000000) ((1685159:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((172960941:ℝ)/200000000) ((90148093:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((93019065633:ℝ)/40000000000) ((723103143:ℝ)/250000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-742856845857:ℝ)/100000000000) ((-23548449338721:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤237
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox38 (x : ℝ) (hl : (19:ℝ)/50 ≤ x) (hu : x ≤ (39:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤112 ∧ |curvaturePoly j (1-x)|≤231 := by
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
  have hq2 := rawBox38 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (286727:ℚ)/200000 ≤ ((results pq38 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq38 []).getD (qidx 2) zeroBox).hi ≤ (1983201:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((286727:ℝ)/200000) ((1983201:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (286727:ℝ)/200000 ≤ (((results pq38 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((261:ℝ)/200) ((131:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((261:ℝ)/200) ((131:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((68121:ℝ)/40000) ((17161:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((17779581:ℝ)/8000000) ((2248091:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((130231:ℝ)/500000) ((36169:ℝ)/125000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((439239249:ℝ)/200000000) ((135701197:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((19532129967:ℝ)/8000000000) ((34033712361:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤112
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((119:ℝ)/100) ((239:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((88831:ℝ)/125000) ((369769:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1682909:ℝ)/1000000) ((1035887:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1983201:ℝ)/500000) ((-286727:ℝ)/200000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((119:ℝ)/100) ((239:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((14161:ℝ)/10000) ((57121:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1685159:ℝ)/1000000) ((13651919:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((88831:ℝ)/125000) ((369769:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((200266171:ℝ)/100000000) ((247576993:ℝ)/100000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-113282424321:ℝ)/20000000000) ((-4060341047:ℝ)/2000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤231
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((261:ℝ)/200) ((131:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((261:ℝ)/200) ((131:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((68121:ℝ)/40000) ((17161:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((17779581:ℝ)/8000000) ((2248091:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((33990291:ℝ)/100000000) ((4738139:ℝ)/12500000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((114641443989:ℝ)/40000000000) ((17776856807:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((5097885921387:ℝ)/1600000000000) ((4458416319291:ℝ)/500000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤112
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((119:ℝ)/100) ((239:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((88831:ℝ)/125000) ((369769:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1682909:ℝ)/1000000) ((1035887:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1983201:ℝ)/500000) ((-286727:ℝ)/200000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((119:ℝ)/100) ((239:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((14161:ℝ)/10000) ((57121:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1685159:ℝ)/1000000) ((13651919:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((10570889:ℝ)/12500000) ((88374791:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((23831674349:ℝ)/10000000000) ((59170901327:ℝ)/20000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-27074499412719:ℝ)/4000000000000) ((-483180584593:ℝ)/200000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤231
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox39 (x : ℝ) (hl : (39:ℝ)/100 ≤ x) (hu : x ≤ (2:ℝ)/5) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤124 ∧ |curvaturePoly j (1-x)|≤224 := by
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
  have hq2 := rawBox39 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (563959:ℚ)/500000 ≤ ((results pq39 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq39 []).getD (qidx 2) zeroBox).hi ≤ (1780253:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((563959:ℝ)/500000) ((1780253:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (563959:ℝ)/500000 ≤ (((results pq39 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((13:ℝ)/10) ((261:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((13:ℝ)/10) ((261:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((169:ℝ)/100) ((68121:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2197:ℝ)/1000) ((17779581:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((69687:ℝ)/250000) ((308749:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((22182069:ℝ)/10000000) ((547387731:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((95309071:ℝ)/50000000) ((121272614613:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤124
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((239:ℝ)/200) ((6:ℝ)/5) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((691251:ℝ)/1000000) ((180313:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1706313:ℝ)/1000000) ((2097271:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1780253:ℝ)/500000) ((-563959:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((239:ℝ)/200) ((6:ℝ)/5) (t^1) := by simpa using ht
      have ht2 : Holds ((57121:ℝ)/40000) ((36:ℝ)/25) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((13651919:ℝ)/8000000) ((216:ℝ)/125) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((691251:ℝ)/1000000) ((180313:ℝ)/250000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((407808807:ℝ)/200000000) ((6291813:ℝ)/2500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-16022277:ℝ)/3125000) ((-32213902039:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤224
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((13:ℝ)/10) ((261:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((13:ℝ)/10) ((261:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((169:ℝ)/100) ((68121:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2197:ℝ)/1000) ((17779581:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((905931:ℝ)/2500000) ((80583489:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((288366897:ℝ)/100000000) ((142868197791:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((1239017923:ℝ)/500000000) ((31652152413993:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤124
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((239:ℝ)/200) ((6:ℝ)/5) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((691251:ℝ)/1000000) ((180313:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1706313:ℝ)/1000000) ((2097271:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1780253:ℝ)/500000) ((-563959:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((239:ℝ)/200) ((6:ℝ)/5) (t^1) := by simpa using ht
      have ht2 : Holds ((57121:ℝ)/40000) ((36:ℝ)/25) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((13651919:ℝ)/8000000) ((216:ℝ)/125) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((165208989:ℝ)/200000000) ((540939:ℝ)/625000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((97466304873:ℝ)/40000000000) ((18875439:ℝ)/6250000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-48066831:ℝ)/7812500) ((-7699122587321:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤224
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox40 (x : ℝ) (hl : (2:ℝ)/5 ≤ x) (hu : x ≤ (41:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤134 ∧ |curvaturePoly j (1-x)|≤218 := by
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
  have hq2 := rawBox40 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (850441:ℚ)/1000000 ≤ ((results pq40 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq40 []).getD (qidx 2) zeroBox).hi ≤ (797303:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((850441:ℝ)/1000000) ((797303:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (850441:ℝ)/1000000 ≤ (((results pq40 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((259:ℝ)/200) ((13:ℝ)/10) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((259:ℝ)/200) ((13:ℝ)/10) (t^1) := by simpa using ht
      have ht2 : Holds ((67081:ℝ)/40000) ((169:ℝ)/100) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((17373979:ℝ)/8000000) ((2197:ℝ)/1000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((148639:ℝ)/500000) ((328363:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((447175673:ℝ)/200000000) ((27551537:ℝ)/10000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((57048432721:ℝ)/40000000000) ((134744207:ℝ)/25000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤134
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((6:ℝ)/5) ((241:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((671637:ℝ)/1000000) ((351361:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1726547:ℝ)/1000000) ((2119349:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-797303:ℝ)/250000) ((-850441:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((6:ℝ)/5) ((241:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((36:ℝ)/25) ((58081:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((216:ℝ)/125) ((13997521:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((671637:ℝ)/1000000) ((351361:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((5179641:ℝ)/2500000) ((510763109:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-46308155543:ℝ)/10000000000) ((-7653969:ℝ)/6250000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤218
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((259:ℝ)/200) ((13:ℝ)/10) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((259:ℝ)/200) ((13:ℝ)/10) (t^1) := by simpa using ht
      have ht2 : Holds ((67081:ℝ)/40000) ((169:ℝ)/100) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((17373979:ℝ)/8000000) ((2197:ℝ)/1000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((38497501:ℝ)/100000000) ((4268719:ℝ)/10000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((115818499307:ℝ)/40000000000) ((358169981:ℝ)/100000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((14775544074739:ℝ)/8000000000000) ((1751674691:ℝ)/250000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤134
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((6:ℝ)/5) ((241:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((671637:ℝ)/1000000) ((351361:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1726547:ℝ)/1000000) ((2119349:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-797303:ℝ)/250000) ((-850441:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((6:ℝ)/5) ((241:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((36:ℝ)/25) ((58081:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((216:ℝ)/125) ((13997521:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((2014911:ℝ)/2500000) ((84678001:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((15538923:ℝ)/6250000) ((123093909269:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-11160265485863:ℝ)/2000000000000) ((-22961907:ℝ)/15625000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤218
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox41 (x : ℝ) (hl : (41:ℝ)/100 ≤ x) (hu : x ≤ (21:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤142 ∧ |curvaturePoly j (1-x)|≤213 := by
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
  have hq2 := rawBox41 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (599327:ℚ)/1000000 ≤ ((results pq41 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq41 []).getD (qidx 2) zeroBox).hi ≤ (285061:ℚ)/100000 := by decide +kernel
  have hg2 : Holds ((599327:ℝ)/1000000) ((285061:ℝ)/100000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (599327:ℝ)/1000000 ≤ (((results pq41 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((129:ℝ)/100) ((259:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((129:ℝ)/100) ((259:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((16641:ℝ)/10000) ((67081:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2146689:ℝ)/1000000) ((17373979:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((316019:ℝ)/1000000) ((348163:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((112480131:ℝ)/50000000) ((69228369:ℝ)/25000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((9973400607:ℝ)/10000000000) ((19122176941:ℝ)/4000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤142
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((241:ℝ)/200) ((121:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((651837:ℝ)/1000000) ((683981:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((871939:ℝ)/500000) ((267291:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-285061:ℝ)/100000) ((-599327:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((241:ℝ)/200) ((121:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((58081:ℝ)/40000) ((14641:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((13997521:ℝ)/8000000) ((1771561:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((651837:ℝ)/1000000) ((683981:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((210137299:ℝ)/100000000) ((32342211:ℝ)/12500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-4173578101:ℝ)/1000000000) ((-34809511487:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤213
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((129:ℝ)/100) ((259:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((129:ℝ)/100) ((259:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((16641:ℝ)/10000) ((67081:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2146689:ℝ)/1000000) ((17373979:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((40766451:ℝ)/100000000) ((90174217:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((14509936899:ℝ)/5000000000) ((17930147571:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((1286568678303:ℝ)/1000000000000) ((4952643827719:ℝ)/800000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤142
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((241:ℝ)/200) ((121:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((651837:ℝ)/1000000) ((683981:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((871939:ℝ)/500000) ((267291:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-285061:ℝ)/100000) ((-599327:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((241:ℝ)/200) ((121:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((58081:ℝ)/40000) ((14641:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((13997521:ℝ)/8000000) ((1771561:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((157092717:ℝ)/200000000) ((82761701:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((50643089059:ℝ)/20000000000) ((3913407531:ℝ)/1250000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-505002950221:ℝ)/100000000000) ((-8389092268367:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤213
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox42 (x : ℝ) (hl : (21:ℝ)/50 ≤ x) (hu : x ≤ (43:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤150 ∧ |curvaturePoly j (1-x)|≤208 := by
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
  have hq2 := rawBox42 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (186149:ℚ)/500000 ≤ ((results pq42 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq42 []).getD (qidx 2) zeroBox).hi ≤ (1271163:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((186149:ℝ)/500000) ((1271163:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (186149:ℝ)/500000 ≤ (((results pq42 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((257:ℝ)/200) ((129:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((257:ℝ)/200) ((129:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((66049:ℝ)/40000) ((16641:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((16974593:ℝ)/8000000) ((2146689:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((10467:ℝ)/31250) ((368119:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((56493483:ℝ)/25000000) ((277931403:ℝ)/100000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((12294955301:ℝ)/20000000000) ((21153423483:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤150
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((121:ℝ)/100) ((243:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((631881:ℝ)/1000000) ((20783:ℝ)/31250) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((219819:ℝ)/125000) ((2154507:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1271163:ℝ)/500000) ((-186149:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((121:ℝ)/100) ((243:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((14641:ℝ)/10000) ((59049:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1771561:ℝ)/1000000) ((14348907:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((631881:ℝ)/1000000) ((20783:ℝ)/31250) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((26598099:ℝ)/12500000) ((523545201:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-75060903987:ℝ)/20000000000) ((-2725407509:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤208
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((257:ℝ)/200) ((129:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((257:ℝ)/200) ((129:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((66049:ℝ)/40000) ((16641:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((16974593:ℝ)/8000000) ((2146689:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((2690019:ℝ)/6250000) ((47487351:ℝ)/100000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((14518825131:ℝ)/5000000000) ((35853150987:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((3159803512357:ℝ)/4000000000000) ((2728791629307:ℝ)/500000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤150
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((121:ℝ)/100) ((243:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((631881:ℝ)/1000000) ((20783:ℝ)/31250) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((219819:ℝ)/125000) ((2154507:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1271163:ℝ)/500000) ((-186149:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((121:ℝ)/100) ((243:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((14641:ℝ)/10000) ((59049:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1771561:ℝ)/1000000) ((14348907:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((76457601:ℝ)/100000000) ((5050269:ℝ)/6250000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3218369979:ℝ)/1250000000) ((127221483843:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-18239799668841:ℝ)/4000000000000) ((-329774308589:ℝ)/500000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤208
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

end EHReflect.Resolution.ABudget
