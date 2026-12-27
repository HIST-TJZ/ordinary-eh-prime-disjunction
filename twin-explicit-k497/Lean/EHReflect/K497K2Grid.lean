import EHReflect.K497K2Rects
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory
set_option maxHeartbeats 2000000
theorem dd_local {h : ℝ→ℝ} (hh : Continuous h) {B a b x y : ℝ}
    (hb : ∀ z∈Icc a b,|h z|≤B) (hx : x∈Icc a b) (hy : y∈Icc a b) :
    |ddAvg h x y|≤B := by
  have hc : Continuous (fun t=>h ((1-t)*x+t*y)) := hh.comp (by fun_prop)
  unfold ddAvg
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  refine (intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    (hc.abs.intervalIntegrable 0 1) (intervalIntegral.intervalIntegrable_const B) ?_).trans_eq (by simp)
  intro t ht
  apply hb
  exact (convex_Icc a b) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem diag_sq_bound {h : ℝ→ℝ} (hh : Continuous h)
    (hK : Continuous (Function.uncurry (K2 h))) {N i : ℕ} (_hN : 0<N) {B : ℝ}
    (hb : ∀ x∈Icc (cell N i) (cell N (i+1)),|h x|≤B) :
    diagCost2 (K2 h) N i≤B^2*(1/(N:ℝ))^2/2 := by
  let a := cell N i
  let b := cell N (i+1)
  have hab : a≤b := cell_mono N (Nat.le_succ i)
  have hp (x : ℝ) (hx : x∈Icc a b) : (∫ y in x..b,K2 h x y)≤B^2*(b-x) := by
    have hc : Continuous (K2 h x) := hK.comp (continuous_const.prodMk continuous_id)
    refine (intervalIntegral.integral_mono_on (μ:=volume) hx.2 (hc.intervalIntegrable x b)
      (intervalIntegral.intervalIntegrable_const (B^2)) ?_).trans_eq (by simp [mul_comm])
    intro y hy
    have he := dd_local hh hb hx ⟨hx.1.trans hy.1,hy.2⟩
    unfold K2
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  unfold diagCost2
  have he := intervalIntegral.integral_mono_on (μ:=volume) hab (outer_tri_general hK hab)
    ((continuous_const.mul (continuous_const.sub continuous_id) : Continuous (fun x=>B^2*(b-x))).intervalIntegrable a b) hp
  rw [intervalIntegral.integral_const_mul] at he
  change _ ≤ B^2 * (∫ x in a..b,(fun _ : ℝ=>b) x-id x) at he
  rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_const b) (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul] at he
  have hh : (∫ x in a..b,id x)=(b^2-a^2)/2 := by simpa only [id_eq] using (integral_id (a:=a) (b:=b))
  rw [hh] at he
  exact he.trans_eq (by rw [←show b-a=1/(N:ℝ) from cell_width N i];ring)

theorem rect_local_bound {h : ℝ→ℝ} (hh : Continuous h)
    (hK : Continuous (Function.uncurry (K2 h))) {N i j : ℕ} (_hN : 0<N) (hij : i+1≤j) {B : ℝ}
    (hb : ∀ x∈Icc (cell N i) (cell N (j+1)),|h x|≤B) :
    rectCost2 (K2 h) N i j≤B^2*(1/(N:ℝ))^2 := by
  let a := cell N i
  let b := cell N (i+1)
  let c := cell N j
  let d := cell N (j+1)
  have hab : a≤b := cell_mono N (Nat.le_succ i)
  have hcd : c≤d := cell_mono N (Nat.le_succ j)
  have hbc : b≤c := cell_mono N hij
  have hp (x : ℝ) (hx : x∈Icc a b) : (∫ y in c..d,K2 h x y)≤B^2*(d-c) := by
    have hc : Continuous (K2 h x) := hK.comp (continuous_const.prodMk continuous_id)
    refine (intervalIntegral.integral_mono_on (μ:=volume) hcd (hc.intervalIntegrable c d)
      (intervalIntegral.intervalIntegrable_const (B^2)) ?_).trans_eq (by simp [mul_comm])
    intro y hy
    have he := dd_local hh hb ⟨hx.1,hx.2.trans (hbc.trans hcd)⟩ ⟨hab.trans (hbc.trans hy.1),hy.2⟩
    unfold K2
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  unfold rectCost2
  refine (intervalIntegral.integral_mono_on (μ:=volume) hab (outer_rect_general hK hab hcd)
    (intervalIntegral.intervalIntegrable_const (B^2*(d-c))) hp).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,show b-a=1/(N:ℝ) from cell_width N i,show d-c=1/(N:ℝ) from cell_width N j]
  ring
def rectPrice2 (N i k : ℕ) (lo hi near : ℕ→ℝ) : ℝ :=
  if k=0 then (near i)^2*(1/(N:ℝ))^2 else
    if k≤3 then min ((near i)^2*(1/(N:ℝ))^2)
      (gapCap lo hi i (i+1+k)^2/(k:ℝ)/((k:ℝ)+2))
    else gapCap lo hi i (i+1+k)^2/(k:ℝ)/((k:ℝ)+2)
theorem grid_bound2 {g h : ℝ→ℝ} (hg : ∀ x,HasDerivAt g (h x) x) (hh : Continuous h)
    (hK : Continuous (Function.uncurry (K2 h))) {N : ℕ} (hN : 0<N)
    (lo hi cur near : ℕ→ℝ)
    (hbox : ∀ i<N,∀ x∈Icc (cell N i) (cell N (i+1)),lo i≤g x ∧ g x≤hi i)
    (hcur : ∀ i<N,∀ x∈Icc (cell N i) (cell N (i+1)),|h x|≤cur i)
    (hnear : ∀ i k,i+1+k<N→k≤3→∀ x∈Icc (cell N i) (cell N (i+1+k+1)),|h x|≤near i) :
    (∫ x in (0:ℝ)..1,∫ y in x..1,K2 h x y)≤
      ∑ i∈range N,((cur i)^2*(1/(N:ℝ))^2/2+
        ∑ k∈range (N-(i+1)),rectPrice2 N i k lo hi near) := by
  rw [triangle_grid_general hK hN]
  apply sum_le_sum
  intro i hi'
  refine add_le_add (diag_sq_bound hh hK hN (hcur i (mem_range.mp hi'))) ?_
  apply sum_le_sum
  intro k hk
  have hj : i+1+k<N := by have := mem_range.mp hk;omega
  have hfar (hk : 0<k) : rectCost2 (K2 h) N i (i+1+k)≤gapCap lo hi i (i+1+k)^2/(k:ℝ)/((k:ℝ)+2) := by
    have h := rect_sq_cap hg hh hK hN (by omega : i+1 < i+1+k) (gapCap_nn lo hi i _)
      (fun x hx y hy=>gapCap_bound (hbox i (by omega) x hx).1 (hbox i (by omega) x hx).2
        (hbox _ hj y hy).1 (hbox _ hj y hy).2)
    convert h using 1
    push_cast
    rw [show (i:ℝ)+1+k-i-1=(k:ℝ) by ring,show (i:ℝ)+1+k-i+1=(k:ℝ)+2 by ring]
  have hnear' (hk : k≤3) : rectCost2 (K2 h) N i (i+1+k)≤(near i)^2*(1/(N:ℝ))^2 :=
    rect_local_bound hh hK hN (by omega) (hnear i k hj hk)
  unfold rectPrice2
  by_cases hk0 : k=0
  · rw [if_pos hk0]
    exact hnear' (by omega)
  rw [if_neg hk0]
  by_cases hk3 : k≤3
  · rw [if_pos hk3]
    exact le_min (hnear' hk3) (hfar (by omega))
  · rw [if_neg hk3]
    exact hfar (by omega)
#print axioms grid_bound2
end EHReflect.Resolution.K497
