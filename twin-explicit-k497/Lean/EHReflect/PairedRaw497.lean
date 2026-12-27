import EHReflect.PairedMark497

noncomputable section
namespace EHReflect.Short
open Finset

theorem Window.marked_raw497 {X w k : ℕ} (h : Window X w) {U : Finset ℕ}
    (hu : U ⊆ large X w) (hl : Real.log (val U) ≤ Real.log X)
    {v B x : ℝ} {F : ℝ → ℝ} (hv : 1 ≤ v) (hv' : v ≤ Real.log X)
    (hF : Ends F) (hc : SmoothCost (k+6) B F) (hx : 0 ≤ x) :
    |v / D X w * raw v (large X w \ U) F x + deriv F x| ≤
      22*B*((66+5*Real.log w)/v + Real.log X/w) := by
  let P := large X w \ U
  let C := mass X P
  let D₀ := D X w
  have hp : Primes P := fun p e => prime_large _ _ _ (mem_sdiff.mp e).1
  have hn := h.D_pos
  have hv0 : 0 < v := by linarith
  have hb := hc.nn
  have hP : Primes (below w ∪ U) := fun p e =>
    (mem_union.mp e).elim (prime_below w p) (fun he => prime_large _ _ _ (hu he))
  have hd : Disjoint (below w) U := disjoint_left.mpr fun _ ha he =>
    (not_le_of_gt (large_mem.mp (hu he)).2.2) ((below_mem.mp ha).2)
  have hcost : cost (below w ∪ U) ≤ 5*Real.log w := by
    rw [cost,sum_union hd]
    exact (add_le_add (cost_below w) (h.cost_extra hu hl)).trans (by linarith [h.lower])
  have hraw := raw_main hv hv' hp hF hc hx
  have hraw' : |v * raw v P F x + harm v X P (deriv F) x| ≤ 66*B*C/v :=
    (le_div_iff₀' hv0).mpr hraw
  have hhm := mass_main hP hv0 hx hc.down (X:=X) (R:=P) fun _ he => avoid_sdiff he
  have hhm' : |harm v X P (deriv F) x - C*deriv F x| ≤ 5*B*C*Real.log w/v := by
    refine hhm.trans ?_
    calc
      B/v*(C*cost (below w ∪ U)) ≤ B/v*(C*(5*Real.log w)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hcost (mass_nn _ _)
      _ = _ := by ring
  have hdiff := h.mass_diff497 hu hl
  have hcD : C ≤ 22*D₀ := (h.mass_extra hu hl).trans
    (mul_le_mul_of_nonneg_left (D_lower h.le) (by norm_num))
  have hδ : |(C-D₀)*deriv F x| ≤ B*C*(Real.log X/w) := by
    rw [abs_mul,abs_of_nonneg hdiff.1]
    refine (mul_le_mul_of_nonneg_left (hc.down.bound _ hx) hdiff.1).trans ?_
    calc
      (C-D₀)*B ≤ (C*(Real.log X/w))*B := mul_le_mul_of_nonneg_right hdiff.2 hb
      _ = _ := by ring
  have he : v / D₀ * raw v P F x + deriv F x =
      ((v*raw v P F x + harm v X P (deriv F) x) -
      (harm v X P (deriv F) x-C*deriv F x) - (C-D₀)*deriv F x)/D₀ := by
    field_simp [hn.ne']; ring
  change |v/D₀ * raw v P F x+deriv F x| ≤ _
  rw [he,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hraw' hhm')) hδ).trans ?_)
  have hf' : 0 ≤ B*((66+5*Real.log w)/v+Real.log X/w) := by positivity
  have ht := mul_le_mul_of_nonneg_left hcD hf'
  convert ht using 1 <;> ring

#print axioms Window.marked_raw497
end EHReflect.Short
