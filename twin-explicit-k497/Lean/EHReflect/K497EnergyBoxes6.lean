import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem energyBox43 (x : ℝ) (hl : (43:ℝ)/100 ≤ x) (hu : x ≤ (11:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤156 ∧ |curvaturePoly j (1-x)|≤203 := by
  have hq0 := rawBox43 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (14161:ℚ)/40000 ≤ ((results pq43 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq43 []).getD (qidx 0) zeroBox).hi ≤ (97051:ℚ)/250000 := by decide +kernel
  have hg0 : Holds ((14161:ℝ)/40000) ((97051:ℝ)/250000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (14161:ℝ)/40000 ≤ (((results pq43 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox43 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (221349:ℚ)/125000 ≤ ((results pq43 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq43 []).getD (qidx 1) zeroBox).hi ≤ (2168157:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((221349:ℝ)/125000) ((2168157:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (221349:ℝ)/125000 ≤ (((results pq43 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox43 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (166777:ℚ)/1000000 ≤ ((results pq43 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq43 []).getD (qidx 2) zeroBox).hi ≤ (2261629:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((166777:ℝ)/1000000) ((2261629:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (166777:ℝ)/1000000 ≤ (((results pq43 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((32:ℝ)/25) ((257:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((32:ℝ)/25) ((257:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((1024:ℝ)/625) ((66049:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((32768:ℝ)/15625) ((16974593:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((14161:ℝ)/40000) ((97051:ℝ)/250000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((885396:ℝ)/390625) ((557216349:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((2668432:ℝ)/9765625) ((149378333821:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤156
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((243:ℝ)/200) ((61:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((152949:ℝ)/250000) ((25839:ℝ)/40000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((221349:ℝ)/125000) ((2168157:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2261629:ℝ)/1000000) ((-166777:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((243:ℝ)/200) ((61:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((59049:ℝ)/40000) ((3721:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((14348907:ℝ)/8000000) ((226981:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((152949:ℝ)/250000) ((25839:ℝ)/40000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((53787807:ℝ)/25000000) ((132257577:ℝ)/50000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-8415521509:ℝ)/2500000000) ((-9848015073:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤203
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((32:ℝ)/25) ((257:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((32:ℝ)/25) ((257:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((1024:ℝ)/625) ((66049:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((32768:ℝ)/15625) ((16974593:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((14161:ℝ)/31250) ((24942107:ℝ)/50000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((28332672:ℝ)/9765625) ((143204601693:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((85389824:ℝ)/244140625) ((38390231791997:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤156
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((243:ℝ)/200) ((61:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((152949:ℝ)/250000) ((25839:ℝ)/40000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((221349:ℝ)/125000) ((2168157:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2261629:ℝ)/1000000) ((-166777:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((243:ℝ)/200) ((61:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((59049:ℝ)/40000) ((3721:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((14348907:ℝ)/8000000) ((226981:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((37166607:ℝ)/50000000) ((1576179:ℝ)/2000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((13070437101:ℝ)/5000000000) ((8067712197:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-513346812049:ℝ)/125000000000) ((-2393067662739:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤203
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox44 (x : ℝ) (hl : (11:ℝ)/25 ≤ x) (hu : x ≤ (9:ℝ)/20) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤161 ∧ |curvaturePoly j (1-x)|≤199 := by
  have hq0 := rawBox44 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (186619:ℚ)/500000 ≤ ((results pq44 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq44 []).getD (qidx 0) zeroBox).hi ≤ (81679:ℚ)/200000 := by decide +kernel
  have hg0 : Holds ((186619:ℝ)/500000) ((81679:ℝ)/200000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (186619:ℝ)/500000 ≤ (((results pq44 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox44 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (890399:ℚ)/500000 ≤ ((results pq44 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq44 []).getD (qidx 1) zeroBox).hi ≤ (6811:ℚ)/3125 := by decide +kernel
  have hg1 : Holds ((890399:ℝ)/500000) ((6811:ℝ)/3125) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (890399:ℝ)/500000 ≤ (((results pq44 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox44 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-10423:ℚ)/500000 ≤ ((results pq44 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq44 []).getD (qidx 2) zeroBox).hi ≤ (2005509:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((-10423:ℝ)/500000) ((2005509:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-10423:ℝ)/500000 ≤ (((results pq44 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((51:ℝ)/40) ((32:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((51:ℝ)/40) ((32:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((2601:ℝ)/1600) ((1024:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((132651:ℝ)/64000) ((32768:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((186619:ℝ)/500000) ((81679:ℝ)/200000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((45410349:ℝ)/20000000) ((217952:ℝ)/78125) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-333536:ℝ)/9765625) ((32088144:ℝ)/9765625) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤161
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((61:ℝ)/50) ((49:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((118321:ℝ)/200000) ((313381:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((890399:ℝ)/500000) ((6811:ℝ)/3125) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2005509:ℝ)/1000000) ((10423:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((61:ℝ)/50) ((49:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((3721:ℝ)/2500) ((2401:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((226981:ℝ)/125000) ((117649:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((118321:ℝ)/200000) ((313381:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((54314339:ℝ)/25000000) ((333739:ℝ)/125000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-4815227109:ℝ)/1600000000) ((25025623:ℝ)/800000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤199
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((51:ℝ)/40) ((32:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((51:ℝ)/40) ((32:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((2601:ℝ)/1600) ((1024:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((132651:ℝ)/64000) ((32768:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((9517569:ℝ)/20000000) ((81679:ℝ)/156250) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((2315927799:ℝ)/800000000) ((6974464:ℝ)/1953125) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-10673152:ℝ)/244140625) ((1026820608:ℝ)/244140625) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤161
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((61:ℝ)/50) ((49:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((118321:ℝ)/200000) ((313381:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((890399:ℝ)/500000) ((6811:ℝ)/3125) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2005509:ℝ)/1000000) ((10423:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((61:ℝ)/50) ((49:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((3721:ℝ)/2500) ((2401:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((226981:ℝ)/125000) ((117649:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((7217581:ℝ)/10000000) ((15355669:ℝ)/20000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3313174679:ℝ)/1250000000) ((16353211:ℝ)/5000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-235946128341:ℝ)/64000000000) ((1226255527:ℝ)/32000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤199
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox45 (x : ℝ) (hl : (9:ℝ)/20 ≤ x) (hu : x ≤ (23:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤166 ∧ |curvaturePoly j (1-x)|≤195 := by
  have hq0 := rawBox45 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (392563:ℚ)/1000000 ≤ ((results pq45 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq45 []).getD (qidx 0) zeroBox).hi ≤ (107167:ℚ)/250000 := by decide +kernel
  have hg0 : Holds ((392563:ℝ)/1000000) ((107167:ℝ)/250000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (392563:ℝ)/1000000 ≤ (((results pq45 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox45 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (89437:ℚ)/50000 ≤ ((results pq45 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq45 []).getD (qidx 1) zeroBox).hi ≤ (273601:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((89437:ℝ)/50000) ((273601:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (89437:ℝ)/50000 ≤ (((results pq45 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox45 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-4971:ℚ)/25000 ≤ ((results pq45 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq45 []).getD (qidx 2) zeroBox).hi ≤ (7083:ℚ)/4000 := by decide +kernel
  have hg2 : Holds ((-4971:ℝ)/25000) ((7083:ℝ)/4000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-4971:ℝ)/25000 ≤ (((results pq45 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((127:ℝ)/100) ((51:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((127:ℝ)/100) ((51:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((16129:ℝ)/10000) ((2601:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2048383:ℝ)/1000000) ((132651:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((392563:ℝ)/1000000) ((107167:ℝ)/250000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((11358499:ℝ)/5000000) ((13953651:ℝ)/5000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-12929571:ℝ)/40000000) ((18422883:ℝ)/6400000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤166
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((49:ℝ)/40) ((123:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((142833:ℝ)/250000) ((607437:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((89437:ℝ)/50000) ((273601:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-7083:ℝ)/4000) ((4971:ℝ)/25000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((49:ℝ)/40) ((123:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((2401:ℝ)/1600) ((15129:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((117649:ℝ)/64000) ((1860867:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((142833:ℝ)/250000) ((607437:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((4382413:ℝ)/2000000) ((33652923:ℝ)/12500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-107158707:ℝ)/40000000) ((75206259:ℝ)/250000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤195
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((127:ℝ)/100) ((51:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((127:ℝ)/100) ((51:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((16129:ℝ)/10000) ((2601:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2048383:ℝ)/1000000) ((132651:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((49855501:ℝ)/100000000) ((5465517:ℝ)/10000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1442529373:ℝ)/500000000) ((711636201:ℝ)/200000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-659408121:ℝ)/1600000000) ((939567033:ℝ)/256000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤166
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((49:ℝ)/40) ((123:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((142833:ℝ)/250000) ((607437:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((89437:ℝ)/50000) ((273601:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-7083:ℝ)/4000) ((4971:ℝ)/25000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((49:ℝ)/40) ((123:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((2401:ℝ)/1600) ((15129:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((117649:ℝ)/64000) ((1860867:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((6998817:ℝ)/10000000) ((74714751:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((214738237:ℝ)/80000000) ((4139309529:ℝ)/1250000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-13180520961:ℝ)/4000000000) ((9250369857:ℝ)/25000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤195
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox46 (x : ℝ) (hl : (23:ℝ)/50 ≤ x) (hu : x ≤ (47:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤170 ∧ |curvaturePoly j (1-x)|≤192 := by
  have hq0 := rawBox46 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (205989:ℚ)/500000 ≤ ((results pq46 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq46 []).getD (qidx 0) zeroBox).hi ≤ (112251:ℚ)/250000 := by decide +kernel
  have hg0 : Holds ((205989:ℝ)/500000) ((112251:ℝ)/250000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (205989:ℝ)/500000 ≤ (((results pq46 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox46 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (897381:ℚ)/500000 ≤ ((results pq46 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq46 []).getD (qidx 1) zeroBox).hi ≤ (1098099:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((897381:ℝ)/500000) ((1098099:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (897381:ℝ)/500000 ≤ (((results pq46 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox46 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-90921:ℚ)/250000 ≤ ((results pq46 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq46 []).getD (qidx 2) zeroBox).hi ≤ (778129:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((-90921:ℝ)/250000) ((778129:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-90921:ℝ)/250000 ≤ (((results pq46 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((253:ℝ)/200) ((127:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((253:ℝ)/200) ((127:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((64009:ℝ)/40000) ((16129:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((16194277:ℝ)/8000000) ((2048383:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((205989:ℝ)/500000) ((112251:ℝ)/250000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((227037393:ℝ)/100000000) ((139458573:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-1466464809:ℝ)/2500000000) ((12550442641:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤170
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((123:ℝ)/100) ((247:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((137749:ℝ)/250000) ((294011:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((897381:ℝ)/500000) ((1098099:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-778129:ℝ)/500000) ((90921:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((123:ℝ)/100) ((247:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((15129:ℝ)/10000) ((61009:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1860867:ℝ)/1000000) ((15069223:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((137749:ℝ)/250000) ((294011:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((110377863:ℝ)/50000000) ((271230453:ℝ)/100000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-47472872161:ℝ)/20000000000) ((5546999289:ℝ)/10000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤192
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((253:ℝ)/200) ((127:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((253:ℝ)/200) ((127:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((64009:ℝ)/40000) ((16129:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((16194277:ℝ)/8000000) ((2048383:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((52115217:ℝ)/100000000) ((14255877:ℝ)/25000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((57440460429:ℝ)/20000000000) ((17711238771:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-186241030743:ℝ)/250000000000) ((1593906215407:ℝ)/500000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤170
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((123:ℝ)/100) ((247:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((137749:ℝ)/250000) ((294011:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((897381:ℝ)/500000) ((1098099:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-778129:ℝ)/500000) ((90921:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((123:ℝ)/100) ((247:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((15129:ℝ)/10000) ((61009:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1860867:ℝ)/1000000) ((15069223:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((16943127:ℝ)/25000000) ((72620717:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((13576477149:ℝ)/5000000000) ((66993921891:ℝ)/20000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-11725799423767:ℝ)/4000000000000) ((1370108824383:ℝ)/2000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤192
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox47 (x : ℝ) (hl : (47:ℝ)/100 ≤ x) (hu : x ≤ (12:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤173 ∧ |curvaturePoly j (1-x)|≤189 := by
  have hq0 := rawBox47 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (215733:ℚ)/500000 ≤ ((results pq47 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq47 []).getD (qidx 0) zeroBox).hi ≤ (58673:ℚ)/125000 := by decide +kernel
  have hg0 : Holds ((215733:ℝ)/500000) ((58673:ℝ)/125000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (215733:ℝ)/500000 ≤ (((results pq47 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox47 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (899487:ℚ)/500000 ≤ ((results pq47 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq47 []).getD (qidx 1) zeroBox).hi ≤ (440367:ℚ)/200000 := by decide +kernel
  have hg1 : Holds ((899487:ℝ)/500000) ((440367:ℝ)/200000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (899487:ℝ)/500000 ≤ (((results pq47 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox47 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-259311:ℚ)/500000 ≤ ((results pq47 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq47 []).getD (qidx 2) zeroBox).hi ≤ (678159:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((-259311:ℝ)/500000) ((678159:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-259311:ℝ)/500000 ≤ (((results pq47 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((63:ℝ)/50) ((253:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((63:ℝ)/50) ((253:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((3969:ℝ)/2500) ((64009:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((250047:ℝ)/125000) ((16194277:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((215733:ℝ)/500000) ((58673:ℝ)/125000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((56667681:ℝ)/25000000) ((111412851:ℝ)/40000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-16598237799:ℝ)/20000000000) ((43408279431:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤173
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((247:ℝ)/200) ((31:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((66327:ℝ)/125000) ((284267:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((899487:ℝ)/500000) ((440367:ℝ)/200000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-678159:ℝ)/500000) ((259311:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((247:ℝ)/200) ((31:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((61009:ℝ)/40000) ((961:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((15069223:ℝ)/8000000) ((29791:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((66327:ℝ)/125000) ((284267:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((222173289:ℝ)/100000000) ((13651377:ℝ)/5000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-651710799:ℝ)/312500000) ((249197871:ℝ)/312500000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤189
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((63:ℝ)/50) ((253:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((63:ℝ)/50) ((253:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((3969:ℝ)/2500) ((64009:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((250047:ℝ)/125000) ((16194277:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((13591179:ℝ)/25000000) ((14844269:ℝ)/25000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3570063903:ℝ)/1250000000) ((28187451303:ℝ)/8000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-4199354163147:ℝ)/4000000000000) ((10982294696043:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤173
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((247:ℝ)/200) ((31:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((66327:ℝ)/125000) ((284267:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((899487:ℝ)/500000) ((440367:ℝ)/200000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-678159:ℝ)/500000) ((259311:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((247:ℝ)/200) ((31:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((61009:ℝ)/40000) ((961:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((15069223:ℝ)/8000000) ((29791:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((16382769:ℝ)/25000000) ((8812277:ℝ)/12500000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((54876802383:ℝ)/20000000000) ((423192687:ℝ)/125000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-20203034769:ℝ)/7812500000) ((7725134001:ℝ)/7812500000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤189
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox48 (x : ℝ) (hl : (12:ℝ)/25 ≤ x) (hu : x ≤ (49:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤176 ∧ |curvaturePoly j (1-x)|≤185 := by
  have hq0 := rawBox48 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (45101:ℚ)/100000 ≤ ((results pq48 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq48 []).getD (qidx 0) zeroBox).hi ≤ (489789:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((45101:ℝ)/100000) ((489789:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (45101:ℝ)/100000 ≤ (((results pq48 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox48 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1801461:ℚ)/1000000 ≤ ((results pq48 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq48 []).getD (qidx 1) zeroBox).hi ≤ (2205827:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1801461:ℝ)/1000000) ((2205827:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1801461:ℝ)/1000000 ≤ (((results pq48 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox48 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-666939:ℚ)/1000000 ≤ ((results pq48 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq48 []).getD (qidx 2) zeroBox).hi ≤ (233287:ℚ)/200000 := by decide +kernel
  have hg2 : Holds ((-666939:ℝ)/1000000) ((233287:ℝ)/200000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-666939:ℝ)/1000000 ≤ (((results pq48 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((251:ℝ)/200) ((63:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((251:ℝ)/200) ((63:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((63001:ℝ)/40000) ((3969:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((15813251:ℝ)/8000000) ((250047:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((45101:ℝ)/100000) ((489789:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((452166711:ℝ)/200000000) ((138967101:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-2647080891:ℝ)/2500000000) ((925916103:ℝ)/500000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤176
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((31:ℝ)/25) ((249:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((510211:ℝ)/1000000) ((54899:ℝ)/100000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1801461:ℝ)/1000000) ((2205827:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-233287:ℝ)/200000) ((666939:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((31:ℝ)/25) ((249:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((961:ℝ)/625) ((62001:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((29791:ℝ)/15625) ((15438249:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((510211:ℝ)/1000000) ((54899:ℝ)/100000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((55845291:ℝ)/25000000) ((549250923:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-14464027287:ℝ)/8000000000) ((41350884939:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤185
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((251:ℝ)/200) ((63:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((251:ℝ)/200) ((63:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((63001:ℝ)/40000) ((3969:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((15813251:ℝ)/8000000) ((250047:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((11320351:ℝ)/20000000) ((30856707:ℝ)/50000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((113493844461:ℝ)/40000000000) ((8754927363:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-166766096133:ℝ)/125000000000) ((58332714489:ℝ)/25000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤176
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((31:ℝ)/25) ((249:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((510211:ℝ)/1000000) ((54899:ℝ)/100000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1801461:ℝ)/1000000) ((2205827:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-233287:ℝ)/200000) ((666939:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((31:ℝ)/25) ((249:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((961:ℝ)/625) ((62001:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((29791:ℝ)/15625) ((15438249:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((15816541:ℝ)/25000000) ((13669851:ℝ)/20000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1731204021:ℝ)/625000000) ((136763479827:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-3601542794463:ℝ)/1600000000000) ((10296370349811:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤185
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

theorem energyBox49 (x : ℝ) (hl : (49:ℝ)/100 ≤ x) (hu : x ≤ (1:ℝ)/2) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤179 ∧ |curvaturePoly j (1-x)|≤182 := by
  have hq0 := rawBox49 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (7353:ℚ)/15625 ≤ ((results pq49 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq49 []).getD (qidx 0) zeroBox).hi ≤ (510203:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((7353:ℝ)/15625) ((510203:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (7353:ℝ)/15625 ≤ (((results pq49 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox49 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (56321:ℚ)/31250 ≤ ((results pq49 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq49 []).getD (qidx 1) zeroBox).hi ≤ (2208247:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((56321:ℝ)/31250) ((2208247:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (56321:ℝ)/31250 ≤ (((results pq49 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox49 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-162389:ℚ)/200000 ≤ ((results pq49 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq49 []).getD (qidx 2) zeroBox).hi ≤ (982899:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((-162389:ℝ)/200000) ((982899:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-162389:ℝ)/200000 ≤ (((results pq49 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((5:ℝ)/4) ((251:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((5:ℝ)/4) ((251:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((25:ℝ)/16) ((63001:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((125:ℝ)/64) ((15813251:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((7353:ℝ)/15625) ((510203:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((56321:ℝ)/25000) ((554269997:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-10230669389:ℝ)/8000000000) ((61923619899:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤179
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((249:ℝ)/200) ((5:ℝ)/4) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((489797:ℝ)/1000000) ((8272:ℝ)/15625) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((56321:ℝ)/31250) ((2208247:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-982899:ℝ)/1000000) ((162389:ℝ)/200000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((249:ℝ)/200) ((5:ℝ)/4) (t^1) := by simpa using ht
      have ht2 : Holds ((62001:ℝ)/40000) ((25:ℝ)/16) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((15438249:ℝ)/8000000) ((125:ℝ)/64) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((489797:ℝ)/1000000) ((8272:ℝ)/15625) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((14023929:ℝ)/6250000) ((2208247:ℝ)/800000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-982899:ℝ)/640000) ((162389:ℝ)/128000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤182
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((5:ℝ)/4) ((251:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((5:ℝ)/4) ((251:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((25:ℝ)/16) ((63001:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((125:ℝ)/64) ((15813251:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((7353:ℝ)/12500) ((128060953:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((56321:ℝ)/20000) ((139121769247:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-2567898016639:ℝ)/1600000000000) ((15542828594649:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤179
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((249:ℝ)/200) ((5:ℝ)/4) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((489797:ℝ)/1000000) ((8272:ℝ)/15625) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((56321:ℝ)/31250) ((2208247:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-982899:ℝ)/1000000) ((162389:ℝ)/200000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((249:ℝ)/200) ((5:ℝ)/4) (t^1) := by simpa using ht
      have ht2 : Holds ((62001:ℝ)/40000) ((25:ℝ)/16) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((15438249:ℝ)/8000000) ((125:ℝ)/64) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((121959453:ℝ)/200000000) ((2068:ℝ)/3125) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3491958321:ℝ)/1250000000) ((2208247:ℝ)/640000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-982899:ℝ)/512000) ((162389:ℝ)/102400) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤182
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

end EHReflect.Resolution.ABudget
