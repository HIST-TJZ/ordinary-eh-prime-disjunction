import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem energyBox29 (x : ℝ) (hl : (29:ℝ)/100 ≤ x) (hu : x ≤ (3:ℝ)/10) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤254 ∧ |curvaturePoly j (1-x)|≤301 := by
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
  have hq2 := rawBox29 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (657387:ℚ)/125000 ≤ ((results pq29 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq29 []).getD (qidx 2) zeroBox).hi ≤ (4538387:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((657387:ℝ)/125000) ((4538387:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (657387:ℝ)/125000 ≤ (((results pq29 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((27:ℝ)/20) ((271:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((27:ℝ)/20) ((271:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((729:ℝ)/400) ((73441:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19683:ℝ)/8000) ((19902511:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((113493:ℝ)/1000000) ((6571:ℝ)/50000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((6921639:ℝ)/4000000) ((442594219:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((479235123:ℝ)/50000000) ((333303679667:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤254
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((229:ℝ)/200) ((23:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((43429:ℝ)/50000) ((886507:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((256357:ℝ)/200000) ((1633189:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-4538387:ℝ)/500000) ((-657387:ℝ)/125000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((229:ℝ)/200) ((23:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((52441:ℝ)/40000) ((529:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12008989:ℝ)/8000000) ((12167:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((43429:ℝ)/50000) ((886507:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((58705753:ℝ)/40000000) ((37563347:ℝ)/20000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-2400806723:ℝ)/200000000) ((-34474031667:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤301
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((27:ℝ)/20) ((271:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((27:ℝ)/20) ((271:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((729:ℝ)/400) ((73441:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19683:ℝ)/8000) ((19902511:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((3064311:ℝ)/20000000) ((1780741:ℝ)/10000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((186884253:ℝ)/80000000) ((119943033349:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((12939348321:ℝ)/1000000000) ((90325297189757:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤254
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((229:ℝ)/200) ((23:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((43429:ℝ)/50000) ((886507:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((256357:ℝ)/200000) ((1633189:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-4538387:ℝ)/500000) ((-657387:ℝ)/125000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((229:ℝ)/200) ((23:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((52441:ℝ)/40000) ((529:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12008989:ℝ)/8000000) ((12167:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((9945241:ℝ)/10000000) ((20389661:ℝ)/20000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((13443617437:ℝ)/8000000000) ((863956981:ℝ)/400000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-55218554629:ℝ)/4000000000) ((-7894553251743:ℝ)/1000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤301
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox30 (x : ℝ) (hl : (3:ℝ)/10 ≤ x) (hu : x ≤ (31:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤220 ∧ |curvaturePoly j (1-x)|≤294 := by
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
  have hq2 := rawBox30 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (239199:ℚ)/50000 ≤ ((results pq30 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq30 []).getD (qidx 2) zeroBox).hi ≤ (8423417:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((239199:ℝ)/50000) ((8423417:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (239199:ℝ)/50000 ≤ (((results pq30 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((269:ℝ)/200) ((27:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((269:ℝ)/200) ((27:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((72361:ℝ)/40000) ((729:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19465109:ℝ)/8000000) ((19683:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((31923:ℝ)/250000) ((1469:ℝ)/10000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((22629087:ℝ)/12500000) ((11502027:ℝ)/5000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((17308678839:ℝ)/2000000000) ((6140670993:ℝ)/400000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤220
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((23:ℝ)/20) ((231:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((8531:ℝ)/10000) ((218077:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((84123:ℝ)/62500) ((426001:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-8423417:ℝ)/1000000) ((-239199:ℝ)/50000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((23:ℝ)/20) ((231:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((529:ℝ)/400) ((53361:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12167:ℝ)/8000) ((12326391:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((8531:ℝ)/10000) ((218077:ℝ)/250000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1934829:ℝ)/1250000) ((98406231:ℝ)/50000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-449481954537:ℝ)/40000000000) ((-126536271:ℝ)/20000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤294
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((269:ℝ)/200) ((27:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((269:ℝ)/200) ((27:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((72361:ℝ)/40000) ((729:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19465109:ℝ)/8000000) ((19683:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((8587287:ℝ)/50000000) ((39663:ℝ)/200000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((6087224403:ℝ)/2500000000) ((310554729:ℝ)/100000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((4656034607691:ℝ)/400000000000) ((165798116811:ℝ)/8000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤220
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((23:ℝ)/20) ((231:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((8531:ℝ)/10000) ((218077:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((84123:ℝ)/62500) ((426001:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-8423417:ℝ)/1000000) ((-239199:ℝ)/50000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((23:ℝ)/20) ((231:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((529:ℝ)/400) ((53361:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12167:ℝ)/8000) ((12326391:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((196213:ℝ)/200000) ((50375787:ℝ)/50000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((44501067:ℝ)/25000000) ((22731839361:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-103830331498047:ℝ)/8000000000000) ((-2910334233:ℝ)/400000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤294
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox31 (x : ℝ) (hl : (31:ℝ)/100 ≤ x) (hu : x ≤ (8:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤187 ∧ |curvaturePoly j (1-x)|≤286 := by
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
  have hq2 := rawBox31 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (4309549:ℚ)/1000000 ≤ ((results pq31 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq31 []).getD (qidx 2) zeroBox).hi ≤ (3887791:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((4309549:ℝ)/1000000) ((3887791:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (4309549:ℝ)/1000000 ≤ (((results pq31 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((67:ℝ)/50) ((269:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((67:ℝ)/50) ((269:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((4489:ℝ)/2500) ((72361:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((300763:ℝ)/125000) ((19465109:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((142543:ℝ)/1000000) ((163023:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((11767277:ℝ)/6250000) ((475809621:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((19345565461:ℝ)/2500000000) ((281324444551:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤187
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((231:ℝ)/200) ((29:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((836977:ℝ)/1000000) ((857457:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((175631:ℝ)/125000) ((1768809:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-3887791:ℝ)/500000) ((-4309549:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((231:ℝ)/200) ((29:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((53361:ℝ)/40000) ((841:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12326391:ℝ)/8000000) ((24389:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((836977:ℝ)/1000000) ((857457:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((40570761:ℝ)/25000000) ((51295461:ℝ)/25000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-3269632231:ℝ)/312500000) ((-229961844189:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤286
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((67:ℝ)/50) ((269:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((67:ℝ)/50) ((269:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((4489:ℝ)/2500) ((72361:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((300763:ℝ)/125000) ((19465109:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((9550381:ℝ)/50000000) ((43853187:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((788407559:ℝ)/312500000) ((127992788049:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((1296152885887:ℝ)/125000000000) ((75676275584219:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤187
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((231:ℝ)/200) ((29:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((836977:ℝ)/1000000) ((857457:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((175631:ℝ)/125000) ((1768809:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-3887791:ℝ)/500000) ((-4309549:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((231:ℝ)/200) ((29:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((53361:ℝ)/40000) ((841:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12326391:ℝ)/8000000) ((24389:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((193341687:ℝ)/200000000) ((24866253:ℝ)/25000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((9371845791:ℝ)/5000000000) ((1487568369:ℝ)/625000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-94819334699:ℝ)/7812500000) ((-53121186007659:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤286
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox32 (x : ℝ) (hl : (8:ℝ)/25 ≤ x) (hu : x ≤ (33:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤156 ∧ |curvaturePoly j (1-x)|≤277 := by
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
  have hq2 := rawBox32 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1922127:ℚ)/500000 ≤ ((results pq32 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq32 []).getD (qidx 2) zeroBox).hi ≤ (7142811:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((1922127:ℝ)/500000) ((7142811:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1922127:ℝ)/500000 ≤ (((results pq32 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((267:ℝ)/200) ((67:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((267:ℝ)/200) ((67:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((71289:ℝ)/40000) ((4489:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19034163:ℝ)/8000000) ((300763:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((78997:ℝ)/500000) ((179733:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((77913003:ℝ)/40000000) ((122457307:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((137026511703:ℝ)/20000000000) ((32064078579:ℝ)/2500000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤156
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((29:ℝ)/25) ((233:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((820267:ℝ)/1000000) ((421003:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((291809:ℝ)/200000) ((1827721:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-7142811:ℝ)/1000000) ((-1922127:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((29:ℝ)/25) ((233:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((841:ℝ)/625) ((54289:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24389:ℝ)/15625) ((12649337:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((820267:ℝ)/1000000) ((421003:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((8462461:ℝ)/5000000) ((425858993:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-387776066379:ℝ)/40000000000) ((-1616508807:ℝ)/312500000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤277
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((267:ℝ)/200) ((67:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((267:ℝ)/200) ((67:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((71289:ℝ)/40000) ((4489:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19034163:ℝ)/8000000) ((300763:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((21092199:ℝ)/100000000) ((12042111:ℝ)/50000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((20802771801:ℝ)/8000000000) ((8204639569:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((36586078624701:ℝ)/4000000000000) ((2148293264793:ℝ)/125000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤156
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((29:ℝ)/25) ((233:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((820267:ℝ)/1000000) ((421003:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((291809:ℝ)/200000) ((1827721:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-7142811:ℝ)/1000000) ((-1922127:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((29:ℝ)/25) ((233:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((841:ℝ)/625) ((54289:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24389:ℝ)/15625) ((12649337:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((23787743:ℝ)/25000000) ((98093699:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((245411369:ℝ)/125000000) ((99225145369:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-90351823466307:ℝ)/8000000000000) ((-46878755403:ℝ)/7812500000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤277
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox33 (x : ℝ) (hl : (33:ℝ)/100 ≤ x) (hu : x ≤ (17:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤127 ∧ |curvaturePoly j (1-x)|≤269 := by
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
  have hq2 := rawBox33 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (3394763:ℚ)/1000000 ≤ ((results pq33 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq33 []).getD (qidx 2) zeroBox).hi ≤ (6532641:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((3394763:ℝ)/1000000) ((6532641:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (3394763:ℝ)/1000000 ≤ (((results pq33 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((133:ℝ)/100) ((267:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((133:ℝ)/100) ((267:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((17689:ℝ)/10000) ((71289:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2352637:ℝ)/1000000) ((19034163:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((173991:ℝ)/1000000) ((196973:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((200572911:ℝ)/100000000) ((502209111:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((60049962707:ℝ)/10000000000) ((465705444249:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤127
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((233:ℝ)/200) ((117:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((803027:ℝ)/1000000) ((826009:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1508067:ℝ)/1000000) ((1880933:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-6532641:ℝ)/1000000) ((-3394763:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((233:ℝ)/200) ((117:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((54289:ℝ)/40000) ((13689:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12649337:ℝ)/8000000) ((1601613:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((803027:ℝ)/1000000) ((826009:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((351379611:ℝ)/200000000) ((220069161:ℝ)/100000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-89425322649:ℝ)/10000000000) ((-184298288507:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤269
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((133:ℝ)/100) ((267:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((133:ℝ)/100) ((267:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((17689:ℝ)/10000) ((71289:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2352637:ℝ)/1000000) ((19034163:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((23140803:ℝ)/100000000) ((52591791:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((26676197163:ℝ)/10000000000) ((134089832637:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((7986645040031:ℝ)/1000000000000) ((124343353614483:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤127
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((233:ℝ)/200) ((117:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((803027:ℝ)/1000000) ((826009:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1508067:ℝ)/1000000) ((1880933:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-6532641:ℝ)/1000000) ((-3394763:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((233:ℝ)/200) ((117:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((54289:ℝ)/40000) ((13689:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12649337:ℝ)/8000000) ((1601613:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((187105291:ℝ)/200000000) ((96643053:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((81871449363:ℝ)/40000000000) ((25748091837:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-10462762749933:ℝ)/1000000000000) ((-42941501222131:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤269
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox34 (x : ℝ) (hl : (17:ℝ)/50 ≤ x) (hu : x ≤ (7:ℝ)/20) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤105 ∧ |curvaturePoly j (1-x)|≤261 := by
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
  have hq2 := rawBox34 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (118219:ℚ)/40000 ≤ ((results pq34 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq34 []).getD (qidx 2) zeroBox).hi ≤ (5950763:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((118219:ℝ)/40000) ((5950763:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (118219:ℝ)/40000 ≤ (((results pq34 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((53:ℝ)/40) ((133:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((53:ℝ)/40) ((133:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((2809:ℝ)/1600) ((17689:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((148877:ℝ)/64000) ((2352637:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((190483:ℝ)/1000000) ((21469:ℝ)/100000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((4112641:ℝ)/2000000) ((1002022:ℝ)/390625) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((332077171:ℝ)/64000000) ((105263046707:ℝ)/10000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤105
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((117:ℝ)/100) ((47:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((78531:ℝ)/100000) ((809517:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((77597:ℝ)/50000) ((30136:ℝ)/15625) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-5950763:ℝ)/1000000) ((-118219:ℝ)/40000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((117:ℝ)/100) ((47:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((13689:ℝ)/10000) ((2209:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1601613:ℝ)/1000000) ((103823:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((78531:ℝ)/100000) ((809517:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((9078849:ℝ)/5000000) ((177049:ℝ)/78125) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-13145235467:ℝ)/1600000000) ((-1618299891:ℝ)/400000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤261
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((53:ℝ)/40) ((133:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((53:ℝ)/40) ((133:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((2809:ℝ)/1600) ((17689:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((148877:ℝ)/64000) ((2352637:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((10095599:ℝ)/40000000) ((2855377:ℝ)/10000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((217969973:ℝ)/80000000) ((66634463:ℝ)/19531250) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((17600090063:ℝ)/2560000000) ((13999985212031:ℝ)/1000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤105
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((117:ℝ)/100) ((47:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((78531:ℝ)/100000) ((809517:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((77597:ℝ)/50000) ((30136:ℝ)/15625) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-5950763:ℝ)/1000000) ((-118219:ℝ)/40000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((117:ℝ)/100) ((47:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((13689:ℝ)/10000) ((2209:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1601613:ℝ)/1000000) ((103823:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((9188127:ℝ)/10000000) ((38047299:ℝ)/40000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1062225333:ℝ)/500000000) ((8321303:ℝ)/3125000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-617826066949:ℝ)/64000000000) ((-189341087247:ℝ)/40000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤261
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox35 (x : ℝ) (hl : (7:ℝ)/20 ≤ x) (hu : x ≤ (9:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤87 ∧ |curvaturePoly j (1-x)|≤253 := by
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
  have hq2 := rawBox35 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (126523:ℚ)/50000 ≤ ((results pq35 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq35 []).getD (qidx 2) zeroBox).hi ≤ (5401217:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((126523:ℝ)/50000) ((5401217:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (126523:ℝ)/50000 ≤ (((results pq35 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((33:ℝ)/25) ((53:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((33:ℝ)/25) ((53:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((1089:ℝ)/625) ((2809:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((35937:ℝ)/15625) ((148877:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((103711:ℝ)/500000) ((232833:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((52498281:ℝ)/25000000) ((13060101:ℝ)/5000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((137783547:ℝ)/31250000) ((15172018553:ℝ)/1600000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤87
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((47:ℝ)/40) ((59:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((767167:ℝ)/1000000) ((396289:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1590857:ℝ)/1000000) ((246417:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-5401217:ℝ)/1000000) ((-126523:ℝ)/50000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((47:ℝ)/40) ((59:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((2209:ℝ)/1600) ((3481:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((103823:ℝ)/64000) ((205379:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((767167:ℝ)/1000000) ((396289:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((74770279:ℝ)/40000000) ((14538603:ℝ)/6250000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-18801636377:ℝ)/2500000000) ((-279489307:ℝ)/80000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤253
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((33:ℝ)/25) ((53:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((33:ℝ)/25) ((53:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((1089:ℝ)/625) ((2809:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((35937:ℝ)/15625) ((148877:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((3422463:ℝ)/12500000) ((12340149:ℝ)/40000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1732443273:ℝ)/625000000) ((692185353:ℝ)/200000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((4546857051:ℝ)/781250000) ((804116983309:ℝ)/64000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤87
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((47:ℝ)/40) ((59:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((767167:ℝ)/1000000) ((396289:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1590857:ℝ)/1000000) ((246417:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-5401217:ℝ)/1000000) ((-126523:ℝ)/50000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((47:ℝ)/40) ((59:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((2209:ℝ)/1600) ((3481:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((103823:ℝ)/64000) ((205379:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((36056849:ℝ)/40000000) ((23381051:ℝ)/25000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3514203113:ℝ)/1600000000) ((857777577:ℝ)/312500000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-1109296546243:ℝ)/125000000000) ((-13135997429:ℝ)/3200000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤253
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

end EHReflect.Resolution.ABudget
