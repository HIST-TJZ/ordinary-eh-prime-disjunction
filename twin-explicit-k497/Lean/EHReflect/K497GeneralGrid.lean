import EHReflect.K497K1GridPartition
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius
theorem outer_rect_general {K : ℝ→ℝ→ℝ} (hc : Continuous (Function.uncurry (K)))
    {a b c d : ℝ} (hab : a≤b) (hcd : c≤d) :
    IntervalIntegrable (fun x=>∫ y in c..d,K x y) volume a b := by
  have hi : Integrable (Function.uncurry (K)) ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp_rw [← int_Icc hcd]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi.integral_prod_left

theorem outer_tri_general {K : ℝ→ℝ→ℝ} (hc : Continuous (Function.uncurry (K)))
    {a b : ℝ} (hab : a≤b) : IntervalIntegrable (fun x=>∫ y in x..b,K x y) volume a b := by
  let f := fun x y : ℝ=>K (x+a) (y+a)
  have hfc : Continuous (Function.uncurry f) := hc.comp ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const))
  have hh := (tri_order (sub_nonneg.mpr hab) (box_continuous hfc)).1
  have ht := hh.comp_add_right (-a)
  have he (x : ℝ) : (∫ y in x+-a..b-a, f (x+-a) y)=∫ y in x..b,K x y := by
    unfold f
    rw [show x+-a+a=x by ring]
    rw [intervalIntegral.integral_comp_add_right (f:=fun y=>K x y)]
    ring_nf
  simp only [sub_eq_add_neg,neg_neg,zero_add,add_assoc,neg_add_cancel,add_zero] at ht
  convert ht using 1
  funext x
  exact (he x).symm

def diagCost2 (K : ℝ→ℝ→ℝ) (N i : ℕ) := ∫ x in cell N i..cell N (i+1),∫ y in x..cell N (i+1),K x y

def rectCost2 (K : ℝ→ℝ→ℝ) (N i j : ℕ) := ∫ x in cell N i..cell N (i+1),∫ y in cell N j..cell N (j+1),K x y

theorem triangle_cell_general {K : ℝ→ℝ→ℝ} (hc : Continuous (Function.uncurry (K))) {N : ℕ} (hN : 0<N)
    {i : ℕ} (hi : i<N) :
    (∫ x in cell N i..cell N (i+1),∫ y in x..1,K x y)=
      diagCost2 K N i+∑ k∈range (N-(i+1)),rectCost2 K N i (i+1+k) := by
  have hmon := cell_mono N (show i ≤ i+1 from Nat.le_succ _)
  have hN' : i+1 ≤ N := by omega
  have hcell := cell_bound hN hN'
  have hbase : IntervalIntegrable (fun x=>∫ y in x..cell N (i+1),K x y) volume (cell N i) (cell N (i+1)) := outer_tri_general hc hmon
  have hrect (k : ℕ) (hk : k∈range (N-(i+1))) : IntervalIntegrable (fun x=>∫ y in cell N (i+1+k)..cell N (i+1+k+1),K x y) volume (cell N i) (cell N (i+1)) :=
    outer_rect_general hc hmon (cell_mono N (Nat.le_succ _))
  have he : (∫ x in cell N i..cell N (i+1),∫ y in x..1,K x y) =
      ∫ x in cell N i..cell N (i+1),((∫ y in x..cell N (i+1),K x y)+∑ k∈range (N-(i+1)),∫ y in cell N (i+1+k)..cell N (i+1+k+1),K x y) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [uIcc_of_le hmon] at hx
    have hcont : Continuous (K x) := hc.comp (continuous_const.prodMk continuous_id)
    have hh := grid_integral (hcont.intervalIntegrable 0 1) hN (i+1) (N-(i+1)) (by omega)
    rw [show i+1+(N-(i+1))=N by omega,cell_top hN] at hh
    rw [← hh,intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable x _) (hcont.intervalIntegrable _ 1)]
  have hsum : IntervalIntegrable (fun x=>∑ k∈range (N-(i+1)),∫ y in cell N (i+1+k)..cell N (i+1+k+1),K x y) volume (cell N i) (cell N (i+1)) := by
    convert IntervalIntegrable.sum _ hrect using 1
    funext x
    rw [Finset.sum_apply]
  rw [he,intervalIntegral.integral_add hbase hsum,intervalIntegral.integral_finset_sum (s:=range (N-(i+1))) (f:=fun k x=>∫ y in cell N (i+1+k)..cell N (i+1+k+1),K x y) hrect]
  rfl

theorem triangle_grid_general {K : ℝ→ℝ→ℝ} (hc : Continuous (Function.uncurry (K))) {N : ℕ} (hN : 0<N) :
    (∫ x in (0:ℝ)..1,∫ y in x..1,K x y)=
    ∑ i∈range N,(diagCost2 K N i+∑ k∈range (N-(i+1)),rectCost2 K N i (i+1+k)) := by
  rw [grid_integral_all (outer_tri_general hc (by norm_num : (0:ℝ)≤1)) hN]
  exact sum_congr rfl fun i hi=>triangle_cell_general hc hN (mem_range.mp hi)

#print axioms triangle_grid_general
end EHReflect.Resolution.K497
