import EHReflect.K497K2Physical
import EHReflect.K497K2NormalAll
import EHReflect.K497K2Grid
noncomputable section
namespace EHReflect.Resolution.K497
open Set ABudget Leibniz Finset
set_option maxHeartbeats 3000000

theorem k2M_pos (s : Bool) : 0<k2M s := by cases s <;> decide
theorem k2_half (s : Bool) : (k2M s/2:ℕ)*2=k2M s := by cases s <;> decide
theorem k2_left_half (s : Bool) {i : ℕ} (hi : i < k2M s/2) {x : ℝ}
    (hx : x∈Icc (cell (k2M s) i) (cell (k2M s) (i+1))) : x≤1/2 := by
  have ht : i+1≤k2M s/2 := by omega
  have h := hx.2.trans (cell_mono (k2M s) ht)
  cases s <;> norm_num [cell,k2M] at h <;> exact h

theorem k2_left_cell (s : Bool) {i : ℕ} (hi : i < k2M s/2) {x : ℝ}
    (hx : x∈Icc (cell (k2M s) i) (cell (k2M s) (i+1))) :
    ((k2LeftLo s i:ℝ)/(k2S:ℝ)≤D 1 (projectedF s) x ∧
     D 1 (projectedF s) x≤(k2LeftHi s i:ℝ)/(k2S:ℝ)) ∧
      |D 2 (projectedF s) x|≤(k2LeftCur s i:ℝ)/10 := by
  have hhalf := k2_left_half s hi hx
  rw [first_formula s hhalf,second_formula s hhalf]
  by_cases hL : i < k2L s
  · have hz : 1 ≤ physLoc s x := by
      have hip : i+1≤k2L s := by omega
      have hh := hx.2.trans (cell_mono (k2M s) hip)
      cases s
      · norm_num [k2L] at hL
      · norm_num [physLoc,physScale,cell,k2M,k2L] at hh ⊢
        linarith
    rw [normalized_right hz,turn_zeroR hz,mul_zero]
    norm_num [k2LeftLo,k2LeftHi,k2LeftCur,hL,k2S]
  · by_cases hU : k2U s ≤ i
    · have hz : physLoc s x ≤ 0 := by
        have hh := (cell_mono (k2M s) hU).trans hx.1
        cases s <;> norm_num [physLoc,physScale,cell,k2M,k2U] at hh ⊢ <;> linarith
      rw [normalized_left hz,turn_zeroL hz,mul_zero]
      norm_num [k2LeftLo,k2LeftHi,k2LeftCur,hL,hU]
    · let j := k2U s-i-1
      have hj : j < 200 := by
        cases s <;> norm_num [k2U,k2L] at hU hL ⊢ <;> dsimp [j,k2U] <;> omega
      have hj' : j+i+1=k2U s := by dsimp [j];omega
      have hzr : physLoc s x∈Icc ((j:ℝ)/200) (((j:ℝ)+1)/200) := by
        have h := hx
        have hjR : (j:ℝ)+(i:ℝ)+1=(k2U s:ℝ) := by exact_mod_cast hj'
        cases s <;> simp only [physLoc,physScale,k2U,if_false,if_true,k2M,cell,Bool.false_eq_true,Bool.true_eq] at h hjR ⊢
        all_goals rcases h with ⟨h1,h2⟩; push_cast at h2; norm_num at h1 h2 hjR ⊢; constructor <;> linarith only [h1,h2,hjR]
      obtain ⟨hs,hcur⟩ := normalizedAll j hj
      have hmid : (zMid j:ℝ)∈Icc ((j:ℝ)/200) (((j:ℝ)+1)/200) := by
        unfold zMid
        push_cast
        constructor <;> linarith
      have hdist : |physLoc s x-(zMid j:ℝ)|≤1/400 := by
        unfold zMid
        push_cast
        exact abs_le.mpr ⟨by linarith only [hzr.1],by linarith only [hzr.2]⟩
      have hLip := slope_local_lip (fun z hz=>hcur z hz.1 hz.2) hzr hmid
      have herror := (hLip.trans (mul_le_mul_of_nonneg_left hdist (show 0≤(k2Tcur j:ℝ)/10/2 by positivity)))
      have hC : (k2LeftCur s i:ℝ)=(physScale s/2)*(k2Tcur j:ℝ) := by
        unfold k2LeftCur
        rw [if_neg (not_or.mpr ⟨hL,hU⟩)]
        cases s <;> norm_num [physScale,j]
        all_goals ring
      have hn : 0<k2M s := k2M_pos s
      have he := ceilDiv_bound (k2LeftCur s i*k2S) (20*k2M s) (by positivity)
      have hE : (k2Tcur j:ℝ)/8000≤(k2Err s i:ℝ)/(k2S:ℝ) := by
        unfold k2Err
        push_cast at he ⊢
        have h := div_le_div_of_nonneg_right he (show 0≤(k2S:ℝ) by positivity)
        have hE : (k2LeftCur s i:ℝ)*(k2S:ℝ)/(20*(k2M s:ℝ))/(k2S:ℝ)=(k2Tcur j:ℝ)/8000 := by
          rw [hC]
          cases s <;> norm_num [k2M,k2S,physScale] <;> ring
        rw [hE] at h
        exact h
      unfold k2LeftLo k2LeftHi
      rw [if_neg hL,if_neg hL,if_neg hU,if_neg hU]
      push_cast
      change (((k2Plo j:ℝ)-(k2Err s i:ℝ))/(k2S:ℝ)≤_ ∧ _≤((k2Phi j:ℝ)+(k2Err s i:ℝ))/(k2S:ℝ)) ∧ _
      rw [sub_div,add_div]
      refine ⟨⟨?_,?_⟩,?_⟩
      · linarith only [hs.1,(abs_le.mp herror).1,hE]
      · linarith only [hs.2,(abs_le.mp herror).2,hE]
      · rw [hC,abs_mul,abs_of_nonneg (show 0≤physScale s/2 by cases s <;> norm_num [physScale])]
        have h := mul_le_mul_of_nonneg_left (hcur _ hzr.1 hzr.2) (show 0≤physScale s/2 by cases s <;> norm_num [physScale])
        convert h using 1
        ring

theorem k2_cover (s : Bool) {i : ℕ} (hi : i < k2M s) {x : ℝ}
    (hx : x∈Icc (cell (k2M s) i) (cell (k2M s) (i+1))) :
    ((k2Lo s i:ℝ)/(k2S:ℝ)≤D 1 (projectedF s) x ∧
     D 1 (projectedF s) x≤(k2Hi s i:ℝ)/(k2S:ℝ)) ∧
      |D 2 (projectedF s) x|≤(k2Cur s i:ℝ)/10 := by
  rw [k2MatchLo s i hi,k2MatchHi s i hi,k2MatchCur s i hi]
  unfold k2ProfileLo k2ProfileHi k2ProfileCur
  by_cases h : i < k2M s/2
  · simp only [if_pos h]
    exact k2_left_cell s h hx
  · simp only [if_neg h]
    let j := k2M s-1-i
    have hj : j < k2M s/2 := by have := k2_half s;dsimp [j];omega
    have hj' : j+i+1=k2M s := by dsimp [j];omega
    have hx' : 1-x∈Icc (cell (k2M s) j) (cell (k2M s) (j+1)) := by
      have hJ : (j:ℝ)+(i:ℝ)+1=(k2M s:ℝ) := by exact_mod_cast hj'
      have hM : 0<(k2M s:ℝ) := by exact_mod_cast k2M_pos s
      rcases hx with ⟨ha,hb⟩
      unfold cell at *
      push_cast at *
      rw [div_le_iff₀ hM] at ha
      rw [le_div_iff₀ hM] at hb
      constructor
      · rw [div_le_iff₀ hM];nlinarith only [hb,hJ]
      · rw [le_div_iff₀ hM];nlinarith only [ha,hJ]
    have hxhalf : 1/2≤x := by have := k2_left_half s hj hx';linarith
    have hyhalf : 1-x≤1/2 := by linarith
    have hleft := k2_left_cell s hj hx'
    rw [projected_first_right s hxhalf,projected_second_right s hxhalf]
    rw [projected_first_left s hyhalf,projected_second_left s hyhalf] at hleft
    push_cast
    change ((-(k2LeftHi s j:ℝ))/(k2S:ℝ)≤_ ∧ _≤(-(k2LeftLo s j:ℝ))/(k2S:ℝ)) ∧ _
    obtain ⟨⟨h1,h2⟩,h3⟩ := hleft
    exact ⟨⟨by rw [neg_div]; linarith only [h2],by rw [neg_div]; linarith only [h1]⟩,h3⟩

#print axioms k2_cover
end EHReflect.Resolution.K497
