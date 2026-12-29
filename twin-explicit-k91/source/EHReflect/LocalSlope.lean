import EHReflect.LocalCollect

/-! The divided difference is constant to the left and vanishes on the right, uniformly in the marked prime. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short SizedLimit

variable {X n : ℕ} {t K r : ℝ}

theorem support (ht : 0 < t) (ht' : 5*t ≤ Four.width n) (x : ℝ)
    (hx : x ≤ 1/2-2*Four.width n ∨ 1/2-Four.width n/2 < x) :
    deriv (quotientStep (approximant n) t) x = 0 := by
  have hp := Four.width_pos n
  rcases hx with hx|hx
  · have he : quotientStep (approximant n) t =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      have hx' : x < 1/2-3*Four.width n/2-t := by linarith only [ht',hx,hp]
      filter_upwards [gt_mem_nhds hx'] with y hy
      rw [quotientStep,stepDiff,approximant,profile_linear hp (by linarith only [hy,ht]),
        profile_linear hp (by linarith only [hy])]
      field_simp
      ring
    rw [he.deriv_eq,deriv_const]
  · apply zero_deriv_tail (b:=1/2-Four.width n/2) _ x hx
    intro y hy
    rw [quotientStep,stepDiff,approximant,profile_zero hp hy.le,
      profile_zero hp (by linarith only [ht,hy]),sub_self,zero_div]

theorem support_mass (hl : 0 < Real.log X) (ht : 0 < t) (ht' : 5*t ≤ Four.width n)
    (hw : 2 ≤ Four.width n * Real.log X) :
    -harm (Real.log X) X ∅ (fun x => -|deriv (quotientStep (approximant n) t) x|) 0 ≤
      315*Real.log X := by
  have hp := Four.width_pos n
  have hc := ((Sharp.two n).quotient ht).down
  apply (sector (a:=1/2-2*Four.width n) (b:=1/2-Four.width n/2)
    hl (by linarith only [Four.width_le n]) (by linarith only [hp])
    hc.nn hc.bound (support ht ht')).trans
  rw [Sharp.second,div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [hw]

theorem shifted (hw : Window X (pre X)) (hz : Sized X 1)
    (ht : 0 < t) (ht' : t ≤ r) (hr : 0 < r) (hr' : 5*r ≤ Four.width n)
    (h : SmoothCost 7 K (approximant n)) (hb : 132*K ≤ Real.log (pre X))
    (hL : 2 ≤ Four.width n*Real.log X) :
    Test.norm X (Lane.squared (rescale 1 (quotientStep (approximant n) t))) ≤ 32768/r := by
  have hg := (approx_explicit n).step_end ht
  apply (norm_bound hw hz hg (h.quotient ht) ((Sharp.two n).quotient ht) hb
    (support_mass hw.log_pos ht (by linarith only [ht',hr']) hL)).trans
  rw [le_div_iff₀ hr]
  linarith only [Sharp.scaled_price hr',hr',Four.width_le n]

#print axioms support
#print axioms support_mass
#print axioms shifted

end EHReflect.Resolution.Localize
