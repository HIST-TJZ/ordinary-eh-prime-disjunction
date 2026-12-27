import EHReflect.K497K1GridInt
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius

def cell (N i : ℕ) : ℝ := (i:ℝ)/N

theorem cell_mono (N : ℕ) : Monotone (cell N) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

theorem cell_zero (N : ℕ) : cell N 0=0 := by simp [cell]
theorem cell_top {N : ℕ} (hN : 0<N) : cell N N=1 := by simp [cell,show (N:ℝ)≠0 by positivity]

theorem cell_bound {N i : ℕ} (hN : 0<N) (hi : i≤N) : cell N i∈Icc (0:ℝ) 1 := by
  exact ⟨by unfold cell; positivity,(cell_mono N hi).trans (cell_top hN).le⟩

theorem sub_interval_integrable {f : ℝ→ℝ} (hf : IntervalIntegrable f volume 0 1)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) : IntervalIntegrable f volume a b :=
  hf.mono_set (by rw [Set.uIcc_of_le hab,Set.uIcc_of_le (show (0:ℝ)≤1 by norm_num)];exact Icc_subset_Icc ha hb)

theorem grid_integral {f : ℝ→ℝ} (hf : IntervalIntegrable f volume 0 1) {N : ℕ} (hN : 0<N)
    (i k : ℕ) (hik : i+k≤N) :
    (∫ x in cell N i..cell N (i+k),f x)=∑ j∈range k,∫ x in cell N (i+j)..cell N (i+j+1),f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hi : i≤N := by omega
    have h1 : i+k≤N := by omega
    have h2 : i+k+1≤N := by omega
    have hA := sub_interval_integrable hf (cell_bound hN hi).1 (cell_mono N (by omega : i ≤ i+k)) (cell_bound hN h1).2
    have hB := sub_interval_integrable hf (cell_bound hN h1).1 (cell_mono N (by omega : i+k ≤ i+k+1)) (cell_bound hN h2).2
    rw [← ih h1,intervalIntegral.integral_add_adjacent_intervals hA hB,Nat.add_assoc]

theorem grid_integral_all {f : ℝ→ℝ} (hf : IntervalIntegrable f volume 0 1) {N : ℕ} (hN : 0<N) :
    (∫ x in (0:ℝ)..1,f x)=∑ j∈range N,∫ x in cell N j..cell N (j+1),f x := by
  simpa only [zero_add,cell_zero,cell_top hN] using grid_integral hf hN 0 N (by omega)

def diagCost (g : ℝ→ℝ) (N i : ℕ) := ∫ x in cell N i..cell N (i+1),∫ y in x..cell N (i+1),pairKernel g x y

def rectCost (g : ℝ→ℝ) (N i j : ℕ) := ∫ x in cell N i..cell N (i+1),∫ y in cell N j..cell N (j+1),pairKernel g x y

theorem triangle_cell {g : ℝ→ℝ} (hc : Continuous (Function.uncurry (pairKernel g))) {N : ℕ} (hN : 0<N)
    {i : ℕ} (hi : i<N) :
    (∫ x in cell N i..cell N (i+1),∫ y in x..1,pairKernel g x y)=
      diagCost g N i+∑ k∈range (N-(i+1)),rectCost g N i (i+1+k) := by
  have hmon := cell_mono N (show i ≤ i+1 from Nat.le_succ _)
  have hN' : i+1 ≤ N := by omega
  have hcell := cell_bound hN hN'
  have hbase : IntervalIntegrable (fun x=>∫ y in x..cell N (i+1),pairKernel g x y) volume (cell N i) (cell N (i+1)) := outer_tri_integrable hc hmon
  have hrect (k : ℕ) (hk : k∈range (N-(i+1))) : IntervalIntegrable (fun x=>∫ y in cell N (i+1+k)..cell N (i+1+k+1),pairKernel g x y) volume (cell N i) (cell N (i+1)) :=
    outer_rect_integrable hc hmon (cell_mono N (Nat.le_succ _))
  have he : (∫ x in cell N i..cell N (i+1),∫ y in x..1,pairKernel g x y) =
      ∫ x in cell N i..cell N (i+1),((∫ y in x..cell N (i+1),pairKernel g x y)+∑ k∈range (N-(i+1)),∫ y in cell N (i+1+k)..cell N (i+1+k+1),pairKernel g x y) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [uIcc_of_le hmon] at hx
    have hcont : Continuous (pairKernel g x) := hc.comp (continuous_const.prodMk continuous_id)
    have hh := grid_integral (hcont.intervalIntegrable 0 1) hN (i+1) (N-(i+1)) (by omega)
    rw [show i+1+(N-(i+1))=N by omega,cell_top hN] at hh
    rw [← hh,intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable x _) (hcont.intervalIntegrable _ 1)]
  have hsum : IntervalIntegrable (fun x=>∑ k∈range (N-(i+1)),∫ y in cell N (i+1+k)..cell N (i+1+k+1),pairKernel g x y) volume (cell N i) (cell N (i+1)) := by
    convert IntervalIntegrable.sum _ hrect using 1
    funext x
    rw [Finset.sum_apply]
  rw [he,intervalIntegral.integral_add hbase hsum,intervalIntegral.integral_finset_sum (s:=range (N-(i+1))) (f:=fun k x=>∫ y in cell N (i+1+k)..cell N (i+1+k+1),pairKernel g x y) hrect]
  rfl

theorem triangle_grid {g : ℝ→ℝ} (hc : Continuous (Function.uncurry (pairKernel g))) {N : ℕ} (hN : 0<N) :
    (∫ x in (0:ℝ)..1,∫ y in x..1,pairKernel g x y)=
    ∑ i∈range N,(diagCost g N i+∑ k∈range (N-(i+1)),rectCost g N i (i+1+k)) := by
  rw [grid_integral_all (outer_tri_integrable hc (by norm_num : (0:ℝ)≤1)) hN]
  exact sum_congr rfl fun i hi=>triangle_cell hc hN (mem_range.mp hi)

#print axioms triangle_grid
end EHReflect.Resolution.K497
