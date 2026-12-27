import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
theorem regularCurveCover (x : ℝ) (hl : 1/50 ≤ x) (hu : x ≤ 1/2)
    (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  by_cases hx : x = 1/2
  · subst x
    exact curveBox49 _ (by norm_num) (by norm_num) j hj
  have hlt : x < 1/2 := lt_of_le_of_ne hu hx
  have hex : ∃ i : ℕ, 2 ≤ i ∧ i ≤ 49 ∧ (i:ℝ)/100 ≤ x ∧ x ≤ ((i:ℝ)+1)/100 := by
    let i := ⌊100*x⌋₊
    have hp : 0 ≤ 100*x := by linarith
    have hlo := Nat.floor_le hp
    have hhi := Nat.lt_floor_add_one (100*x)
    have hi2 : 2 ≤ i := by
      exact Nat.le_floor (by linarith only [hl] : (2:ℝ) ≤ 100*x)
    have hil : (i:ℝ) < 50 := by dsimp [i]; linarith only [hlo,hlt]
    have hin : i < 50 := by exact_mod_cast hil
    exact ⟨i,hi2,by omega,by dsimp [i]; linarith,by dsimp [i]; linarith⟩
  obtain ⟨i,hi2,hi49,hlo,hhi⟩ := hex
  interval_cases i
  · exact curveBox2 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox3 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox4 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox5 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox6 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox7 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox8 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox9 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox10 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox11 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox12 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox13 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox14 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox15 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox16 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox17 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox18 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox19 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox20 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox21 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox22 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox23 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox24 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox25 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox26 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox27 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox28 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox29 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox30 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox31 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox32 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox33 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox34 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox35 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox36 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox37 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox38 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox39 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox40 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox41 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox42 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox43 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox44 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox45 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox46 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox47 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox48 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj
  · exact curveBox49 x (by norm_num at hlo ⊢; exact hlo) (by linarith only [hhi]) j hj


theorem leftCurveCover (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  by_cases h : x ≤ 1/50
  · exact curveBoxTail x (by simpa using hx0) h j hj
  · exact regularCurveCover x (le_of_not_ge h) hx1 j hj

theorem allCurveCover (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (j : ℕ) (hj : j=2 ∨ j=3) : |curvaturePoly j x|≤520 := by
  by_cases h : x≤1/2
  · exact (leftCurveCover x hx.1 h j hj).1
  · have hh := (leftCurveCover (1-x) (by linarith only [hx.2]) (by linarith only [le_of_not_ge h]) j hj).2
    rwa [show 1-(1-x)=x by ring] at hh

theorem revBound520 {j : ℕ} (hj : j=2 ∨ j=3) (x : ℝ) (hx : 0≤x) :
    |reversePower j x|≤520 ∧ |revFirst j x|≤520 ∧ |revSecond j x|≤520 := by
  rcases le_or_gt x (3/4) with h|h
  · let t:=2*x
    let z:=3-4*x
    have ht : 0≤t := by dsimp [t]; positivity
    have ht' : t≤3/2 := by dsimp [t]; linarith
    have h0 : |Real.smoothTransition z|≤1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg z)]
      exact Real.smoothTransition.le_one z
    have h1 := firstGlobal3 z
    have h2 := secondGlobal13 z
    have hpow (n : ℕ) : |t^n|≤(3/2:ℝ)^n := by
      rw [abs_of_nonneg (pow_nonneg ht _)]
      exact pow_le_pow_left₀ ht ht' n
    have bound (v C : ℝ) (n : ℕ) (hc : 0≤C) (k : ℝ) (hv : |v|≤k) :
        |C*t^n*v| ≤ C*(3/2)^n*k := by
      rw [abs_mul,abs_mul,abs_of_nonneg hc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hpow n) hc) hv (abs_nonneg _) (by positivity)
    have b0 := bound (Real.smoothTransition z) 1 j (by norm_num) 1 h0
    have b1a := bound (Real.smoothTransition z) (2*(j:ℝ)) (j-1) (by positivity) 1 h0
    have b1b := bound (D 1 Real.smoothTransition z) 4 j (by norm_num) 3 h1
    have b2a := bound (Real.smoothTransition z) (4*(j:ℝ)*(j-1)) (j-2)
      (by rcases hj with rfl|rfl <;> norm_num) 1 h0
    have b2b := bound (D 1 Real.smoothTransition z) (16*(j:ℝ)) (j-1) (by positivity) 3 h1
    have b2c := bound (D 2 Real.smoothTransition z) 16 j (by norm_num) 13 h2
    have b0' : |reversePower j x|≤(3/2:ℝ)^j := by
      unfold reversePower clipTail
      rw [show 3-2*(2*x)=3-4*x by ring]
      simpa only [one_mul,mul_one,t,z] using b0
    have b1' : |revFirst j x|≤2*j*(3/2:ℝ)^(j-1)+4*(3/2:ℝ)^j*3 := by
      unfold revFirst
      refine (abs_sub _ _).trans ?_
      simpa only [t,z,mul_one] using add_le_add b1a b1b
    have b2' : |revSecond j x|≤520 := by
      by_cases hZ : z≤1
      · have hz0 : 0≤z := by dsimp [z]; linarith
        have hh := allCurveCover z ⟨hz0,hZ⟩ j hj
        have he : (3-z)/2=t := by dsimp [z,t]; ring
        have he' : curvaturePoly j z = revSecond j x := by unfold curvaturePoly revSecond; rw [he]
        rwa [he'] at hh
      · have hz' : 1<z := lt_of_not_ge hZ
        have he1 := transitionD_right 0 z hz'
        have he2 := transitionD_right 1 z hz'
        unfold revSecond
        change |4*j*(j-1)*t^(j-2)*Real.smoothTransition z - 16*j*t^(j-1)*D 1 Real.smoothTransition z +16*t^j*D 2 Real.smoothTransition z|≤520
        rw [he1,he2,mul_zero,mul_zero,sub_zero,add_zero]
        rcases hj with rfl|rfl <;> exact b2a.trans (by norm_num)
    rcases hj with rfl|rfl <;> exact ⟨b0'.trans (by norm_num),b1'.trans (by norm_num),b2'⟩
  · have hz : 3-4*x<0 := by linarith
    have h0 := Real.smoothTransition.zero_of_nonpos hz.le
    have h1 := transitionD_left 1 _ hz
    have h2 := transitionD_left 2 _ hz
    norm_num [reversePower,clipTail,show 3-2*(2*x)=3-4*x by ring,h0,revFirst,revSecond,h1,h2]

theorem reverseSmooth520 {j : ℕ} (hj : j=2 ∨ j=3) : SmoothCost 2 520 (reversePower j) := by
  refine ⟨fun x hx => (revBound520 hj x hx).1,revFirst j,revFirst_deriv hj,
    fun x hx => (revBound520 hj x hx).2.1,revSecond j,revSecond_deriv hj,revSecond_cont j,?_⟩
  intro x hx
  exact (revBound520 hj x hx).2.2

#print axioms reverseSmooth520
end EHReflect.Resolution.ABudget
