import EHReflect.K497K2Cover
noncomputable section
namespace EHReflect.Resolution.K497
open Finset Set Leibniz
set_option maxHeartbeats 2000000
def k2den : ℝ := (k2S:ℝ)^2*(k2W:ℝ)
theorem k2den_pos : 0<k2den := by norm_num [k2den,k2S,k2W]
def k2rlo (s : Bool) (i : ℕ) : ℝ := (k2Lo s i:ℝ)/(k2S:ℝ)
def k2rhi (s : Bool) (i : ℕ) : ℝ := (k2Hi s i:ℝ)/(k2S:ℝ)
def k2rcur (s : Bool) (i : ℕ) : ℝ := (k2Cur s i:ℝ)/10
def k2rnear (s : Bool) (i : ℕ) : ℝ := (k2Near s i:ℝ)/10
theorem k2Gap_real (s : Bool) (i j : ℕ) :
    gapCap (k2rlo s) (k2rhi s) i j=(k2Gap s i j:ℝ)/(k2S:ℝ) := by
  unfold gapCap k2rlo k2rhi k2Gap
  rw [←sub_div,←sub_div,abs_div,abs_div,abs_of_pos (show 0<(k2S:ℝ) by norm_num [k2S])]
  push_cast
  rw [max_div_div_right (by norm_num [k2S] : 0≤(k2S:ℝ))]
  congr 1
  simp only [Int.cast_natAbs,Int.cast_abs,Int.cast_sub]

theorem k2_diag_upper (s : Bool) (i : ℕ) :
    (k2rcur s i)^2*(1/(k2M s:ℝ))^2/2≤(k2Diag s i:ℝ)/k2den := by
  have hh := ceilDiv_bound ((k2Cur s i)^2*k2S^2*k2W) (200*(k2M s)^2) (by have := k2M_pos s; positivity)
  unfold k2rcur k2Diag k2den
  push_cast at hh ⊢
  have h := div_le_div_of_nonneg_right hh (show 0≤(k2S:ℝ)^2*(k2W:ℝ) by norm_num [k2S,k2W])
  convert h using 1
  have hM : (k2M s:ℝ)≠0 := by exact_mod_cast (k2M_pos s).ne'
  field_simp [hM,k2S,k2W]
  ring

theorem k2_local_upper (s : Bool) (i : ℕ) :
    (k2rnear s i)^2*(1/(k2M s:ℝ))^2≤(k2Local s i:ℝ)/k2den := by
  have hh := ceilDiv_bound ((k2Near s i)^2*k2S^2*k2W) (100*(k2M s)^2) (by have := k2M_pos s; positivity)
  unfold k2rnear k2Local k2den
  push_cast at hh ⊢
  have h := div_le_div_of_nonneg_right hh (show 0≤(k2S:ℝ)^2*(k2W:ℝ) by norm_num [k2S,k2W])
  convert h using 1
  have hM : (k2M s:ℝ)≠0 := by exact_mod_cast (k2M_pos s).ne'
  field_simp [hM,k2S,k2W]
  ring

theorem k2_far_upper (s : Bool) (i k : ℕ) (hk : 0<k) :
    gapCap (k2rlo s) (k2rhi s) i (i+1+k)^2/(k:ℝ)/((k:ℝ)+2)≤
      ((k2Gap s i (i+1+k):ℝ)^2*(k2Weight k:ℝ))/k2den := by
  have hh := ceilDiv_bound k2W (k*(k+2)) (by positivity)
  rw [k2Gap_real]
  unfold k2Weight
  rw [if_neg hk.ne']
  push_cast at hh ⊢
  have h := mul_le_mul_of_nonneg_left hh (show 0≤(k2Gap s i (i+1+k):ℝ)^2 by positivity)
  have h' := div_le_div_of_nonneg_right h k2den_pos.le
  convert h' using 1
  unfold k2den
  have hK : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have hK' : (k:ℝ)+2≠0 := by positivity
  field_simp [hK,hK',k2S,k2W]
  ring

theorem k2_rect_upper (s : Bool) (i k : ℕ) :
    rectPrice2 (k2M s) i k (k2rlo s) (k2rhi s) (k2rnear s)≤(k2Rect s i k:ℝ)/k2den := by
  unfold rectPrice2 k2Rect
  by_cases hk : k=0
  · rw [if_pos hk,if_pos hk];exact k2_local_upper s i
  rw [if_neg hk,if_neg hk]
  by_cases hk3 : k≤3
  · rw [if_pos hk3,if_pos hk3]
    push_cast
    rw [←min_div_div_right k2den_pos.le]
    exact min_le_min (k2_local_upper s i) (k2_far_upper s i k (Nat.pos_of_ne_zero hk))
  · rw [if_neg hk3,if_neg hk3]
    push_cast
    exact k2_far_upper s i k (Nat.pos_of_ne_zero hk)

theorem k2_near_cover (s : Bool) (i k : ℕ) (h : i+1+k<k2M s) (hk : k≤3) {x : ℝ}
    (hx : x∈Icc (cell (k2M s) i) (cell (k2M s) (i+1+k+1))) :
    |D 2 (projectedF s) x|≤k2rnear s i := by
  have hn : i<k2M s := by omega
  have hnear (j : ℕ) (hj : j≤4) : k2Cur s (i+j)≤k2Near s i := by
    rw [k2MatchNear s i hn]
    unfold k2NearCheck
    interval_cases j <;> (try simp only [Nat.add_zero]) <;> omega
  have hcell (j : ℕ) (hj : j≤1+k) (hx : x∈Icc (cell (k2M s) (i+j)) (cell (k2M s) (i+j+1))) :
      |D 2 (projectedF s) x|≤k2rnear s i := by
    have hh := (k2_cover s (by omega : i+j<k2M s) hx).2
    exact hh.trans (div_le_div_of_nonneg_right (by exact_mod_cast hnear j (by omega)) (by norm_num))
  interval_cases k
  · by_cases h0 : x≤cell (k2M s) (i+1)
    · exact hcell 0 (by omega) (by simpa only [add_zero] using And.intro hx.1 h0)
    exact hcell 1 (by omega) ⟨le_of_lt (lt_of_not_ge h0),by simpa only [Nat.add_assoc] using hx.2⟩
  · by_cases h0 : x≤cell (k2M s) (i+1)
    · exact hcell 0 (by omega) (by simpa only [add_zero] using And.intro hx.1 h0)
    by_cases h1 : x≤cell (k2M s) (i+2)
    · exact hcell 1 (by omega) ⟨le_of_lt (lt_of_not_ge h0),by simpa only [Nat.add_assoc] using h1⟩
    exact hcell 2 (by omega) ⟨le_of_lt (lt_of_not_ge h1),by simpa only [Nat.add_assoc] using hx.2⟩
  · by_cases h0 : x≤cell (k2M s) (i+1)
    · exact hcell 0 (by omega) (by simpa only [add_zero] using And.intro hx.1 h0)
    by_cases h1 : x≤cell (k2M s) (i+2)
    · exact hcell 1 (by omega) ⟨le_of_lt (lt_of_not_ge h0),by simpa only [Nat.add_assoc] using h1⟩
    by_cases h2 : x≤cell (k2M s) (i+3)
    · exact hcell 2 (by omega) ⟨le_of_lt (lt_of_not_ge h1),by simpa only [Nat.add_assoc] using h2⟩
    exact hcell 3 (by omega) ⟨le_of_lt (lt_of_not_ge h2),by simpa only [Nat.add_assoc] using hx.2⟩
  · by_cases h0 : x≤cell (k2M s) (i+1)
    · exact hcell 0 (by omega) (by simpa only [add_zero] using And.intro hx.1 h0)
    by_cases h1 : x≤cell (k2M s) (i+2)
    · exact hcell 1 (by omega) ⟨le_of_lt (lt_of_not_ge h0),by simpa only [Nat.add_assoc] using h1⟩
    by_cases h2 : x≤cell (k2M s) (i+3)
    · exact hcell 2 (by omega) ⟨le_of_lt (lt_of_not_ge h1),by simpa only [Nat.add_assoc] using h2⟩
    by_cases h3 : x≤cell (k2M s) (i+4)
    · exact hcell 3 (by omega) ⟨le_of_lt (lt_of_not_ge h2),by simpa only [Nat.add_assoc] using h3⟩
    exact hcell 4 (by omega) ⟨le_of_lt (lt_of_not_ge h3),by simpa only [Nat.add_assoc] using hx.2⟩

theorem k2_integral_bound (s : Bool) :
    (∫ x in (0:ℝ)..1,∫ y in x..1,K2 (D 2 (projectedF s)) x y)≤(k2Bill s:ℝ)/k2den := by
  have hF := projectTower (rawTower s)
  have hK := K2_cont (towerCont hF 2) (show 0≤(if s then 41568 else 2598:ℝ) by cases s <;> norm_num) (projected_Lip s)
  have hh := grid_bound2 (N:=k2M s) (hF 1) (towerCont hF 2) hK (k2M_pos s)
    (k2rlo s) (k2rhi s) (k2rcur s) (k2rnear s)
    (fun i hi x hx=>(k2_cover s hi hx).1) (fun i hi x hx=>(k2_cover s hi hx).2)
    (fun i k hi hk x hx=>k2_near_cover s i k hi hk hx)
  refine hh.trans ?_
  unfold k2Bill
  push_cast
  rw [Finset.sum_div]
  apply sum_le_sum
  intro i hi
  rw [add_div,sum_div]
  exact add_le_add (k2_diag_upper s i) (sum_le_sum fun k _=>k2_rect_upper s i k)
#print axioms k2_integral_bound
end EHReflect.Resolution.K497
