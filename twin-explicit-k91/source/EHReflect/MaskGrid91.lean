import EHReflect.MaskedPiece91
noncomputable section
namespace EHReflect.Arithmetic.Mask91
open Short Finset Limit Filter Topology MeasureTheory Set Moments

def step (tau : ℝ) := tau/100000
def grid (tau : ℝ) : Finset ℕ := range (⌈1/step tau⌉₊+1)
def hat (tau : ℝ) (j : ℕ) (y : ℝ) :=
  clamp ((y-((j:ℝ)-1)*step tau)/step tau)*
  clamp ((((j:ℝ)+2)*step tau-y)/step tau)
def hatSum (tau y : ℝ) := ∑ j∈grid tau,hat tau j y
def bin (tau : ℝ) (j : ℕ) (y : ℝ) := hat tau j y/max 1 (hatSum tau y)
def base (tau : ℝ) (j : ℕ) := max (tau/4) (((j:ℝ)-1)*step tau)
def rad (tau : ℝ) (j : ℕ) := (499/1000)*base tau j

theorem step_pos {tau : ℝ} (ht : 0 < tau) : 0 < step tau := by unfold step;positivity
theorem hat_nn (tau : ℝ) (j : ℕ) (y : ℝ) : 0 ≤ hat tau j y := mul_nonneg (clamp_nn _) (clamp_nn _)
theorem hat_cont (tau : ℝ) (j : ℕ) : Continuous (hat tau j) := by
  unfold hat clamp
  fun_prop
theorem bin_nn (tau : ℝ) (j : ℕ) (y : ℝ) : 0 ≤ bin tau j y :=
  div_nonneg (hat_nn _ _ _) (zero_le_one.trans (le_max_left _ _))
theorem bin_cont (tau : ℝ) (j : ℕ) : Continuous (bin tau j) :=
  (hat_cont _ _).div (continuous_const.max (continuous_finset_sum _ fun _ _=>hat_cont _ _))
    (fun _=>(zero_lt_one.trans_le (le_max_left _ _)).ne')
theorem hat_zero_left {tau y : ℝ} (ht : 0 < tau) {j : ℕ} (hy : y ≤ ((j:ℝ)-1)*step tau) :
    hat tau j y=0 := by
  unfold hat
  rw [clamp_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (step_pos ht).le),zero_mul]
theorem hat_zero_right {tau y : ℝ} (ht : 0 < tau) {j : ℕ} (hy : ((j:ℝ)+2)*step tau ≤ y) :
    hat tau j y=0 := by
  unfold hat
  rw [clamp_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (step_pos ht).le),mul_zero]
theorem hat_one {tau y : ℝ} (ht : 0 < tau) {j : ℕ}
    (hy : (j:ℝ)*step tau ≤ y) (hy' : y ≤ ((j:ℝ)+1)*step tau) : hat tau j y=1 := by
  unfold hat
  have h := step_pos ht
  rw [clamp_one ((one_le_div h).mpr (by linarith)),clamp_one ((one_le_div h).mpr (by linarith)),one_mul]
theorem sum_ge {tau y : ℝ} (ht : 0 < tau) (hy : 0 ≤ y) (hy' : y ≤ 1) : 1 ≤ hatSum tau y := by
  let j := ⌊y/step tau⌋₊
  have hs := step_pos ht
  have hj1 : (j:ℝ) ≤ y/step tau := Nat.floor_le (div_nonneg hy hs.le)
  have hj2 : y/step tau < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hceil : (j:ℝ) ≤ (⌈1/step tau⌉₊:ℕ) := hj1.trans ((div_le_div_of_nonneg_right hy' hs.le).trans (Nat.le_ceil _))
  have hj : j∈grid tau := by unfold grid;apply Finset.mem_range.mpr;exact Nat.lt_succ_of_le (by exact_mod_cast hceil)
  have h := hat_one ht ((le_div_iff₀ hs).mp hj1) ((div_lt_iff₀ hs).mp hj2).le
  rw [←h]
  exact single_le_sum (fun i _=>hat_nn tau i y) hj
theorem bin_total {tau y : ℝ} (ht : 0 < tau) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    ∑ j∈grid tau,bin tau j y=1 := by
  simp only [bin,← sum_div]
  change hatSum tau y/max 1 (hatSum tau y)=1
  have h := sum_ge ht hy hy'
  rw [max_eq_right h,div_self (zero_lt_one.trans_le h).ne']
theorem bin_sum_le (tau y : ℝ) : ∑ j∈grid tau,bin tau j y ≤ 1 := by
  simp only [bin,← sum_div]
  change hatSum tau y/max 1 (hatSum tau y) ≤ 1
  exact (div_le_one (zero_lt_one.trans_le (le_max_left _ _))).mpr (le_max_right _ _)

theorem base_bounds {tau : ℝ} (ht : 0 < tau) (ht' : tau ≤ 1) {j : ℕ} (hj : j∈grid tau) :
    tau/4 ≤ base tau j ∧ base tau j ≤ 1 := by
  refine ⟨le_max_left _ _,max_le (by linarith) ?_⟩
  have hs := step_pos ht
  have hj' : j ≤ ⌈1/step tau⌉₊ := Nat.le_of_lt_succ (mem_range.mp hj)
  have hceil : (⌈1/step tau⌉₊:ℝ) < 1/step tau+1 := Nat.ceil_lt_add_one (by positivity)
  have hc : (j:ℝ) ≤ (⌈1/step tau⌉₊:ℕ) := by exact_mod_cast hj'
  have he : (j:ℝ)-1 ≤ 1/step tau := by linarith
  exact (le_div_iff₀ hs).mp he

theorem radius_room {tau δ : ℝ} (ht : 0 < tau) (ht' : tau ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ tau/1000000)
    {j : ℕ} (hj : j∈grid tau) :
    0 < rad tau j ∧ rad tau j ≤ 501/1000 ∧ 2*rad tau j+δ < base tau j := by
  obtain ⟨h1,h2⟩ := base_bounds ht ht' hj
  unfold rad
  constructor
  · have h : 0 < base tau j := (by positivity : 0 < tau/4).trans_le h1
    positivity
  constructor  <;> linarith

theorem bin_support {tau y : ℝ} (ht : 0 < tau) (hy : tau/2 ≤ y) {j : ℕ} (hn : bin tau j y ≠ 0) :
    base tau j < y ∧ y ≤ (100012/100000)*base tau j := by
  have hhat : hat tau j y ≠ 0 := fun h=>hn (by simp [bin,h])
  have h1 : ((j:ℝ)-1)*step tau < y := by
    by_contra! h
    exact hhat (hat_zero_left ht h)
  have h2 : y < ((j:ℝ)+2)*step tau := by
    by_contra! h
    exact hhat (hat_zero_right ht h)
  constructor
  · exact max_lt (by linarith) h1
  · have hh : y ≤ base tau j+3*step tau := by
      have h := le_max_right (tau/4) (((j:ℝ)-1)*step tau)
      change ((j:ℝ)-1)*step tau ≤ base tau j at h
      linarith
    have hbase : tau/4 ≤ base tau j := le_max_left _ _
    unfold step at hh
    linarith

theorem price_point {tau y m : ℝ} (ht : 0 < tau) (hy : tau/2 ≤ y)
    (hm : 0 < m) (hym : (999/1000)*m ≤ y) {j : ℕ} (hn : bin tau j y ≠ 0) :
    (21/10)/rad tau j^2*y ≤ (85/10)/m := by
  obtain ⟨hbase,hyb⟩ := bin_support ht hy hn
  have hb : 0 < base tau j := (by positivity : 0 < tau/4).trans_le (le_max_left _ _)
  have hy0 : 0 ≤ y := by linarith
  have hm' : m ≤ (1000/999)*y := by linarith
  have h1 := mul_le_mul_of_nonneg_left hm' hy0
  have h2 := pow_le_pow_left₀ hy0 hyb 2
  have h3 : (21/10)*y*m ≤ (85/10)*rad tau j^2 := by
    unfold rad
    nlinarith only [h1,h2,sq_nonneg (base tau j)]
  have hr : 0 < (499/1000)*base tau j := by positivity
  rw [div_mul_eq_mul_div]
  exact (div_le_div_iff₀ (sq_pos_of_pos (show 0 < rad tau j from hr)) hm).mpr h3

#print axioms bin_total
#print axioms radius_room
#print axioms price_point
end EHReflect.Arithmetic.Mask91
