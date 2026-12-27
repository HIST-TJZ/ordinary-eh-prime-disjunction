import EHReflect.RadiusSharpBend
import EHReflect.LocalTail
import EHReflect.RadiusFastProfile
import EHReflect.RadiusSharpBend

/-! Actual low derivative norm and the compact quotient support replace
the two global squared majorants in the boundary charge. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Short SizedLimit
open Radius

variable {X n : ℕ} {t K r : ℝ}

def compactBound25 (n : ℕ) := 26/Four.width n

theorem compact_first25 (n : ℕ) : SmoothCost 1 (7/2) (approximant n) := by
  refine ⟨fun x hx => (approximant_le n hx).trans (by norm_num),deriv (approximant n),
    (approx_bend n).first,?_⟩
  refine ⟨(contDiff_infty_iff_deriv.mp (Four.profile_smooth _)).2.continuous,?_⟩
  intro x _
  obtain ⟨h1,h2⟩ := approx_range n x
  exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩

theorem compact_second25 (n : ℕ) : SmoothCost 2 (compactBound25 n) (approximant n) := by
  have hw := width_pos n
  have h4 : 7/2 ≤ compactBound25 n := (le_div_iff₀ hw).mpr (by linarith only [width_le n])
  refine ⟨fun x hx => ((compact_first25 n).bound x hx).trans h4,deriv (approximant n),
    (approx_bend n).first,?_⟩
  refine ⟨fun x hx => ((compact_first25 n).down.bound x hx).trans h4,deriv (deriv (approximant n)),
    (approx_bend n).second.1,?_⟩
  refine ⟨continuous_iff_continuousAt.mpr fun x =>
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (Four.profile_smooth _)).2).2.continuous.continuousAt),?_⟩
  intro x hx
  rcases le_or_gt x 1 with h|h
  · exact (approx_bend26 n).second.2 x ⟨hx,h⟩
  · rw [approx_curvature_zero_right (by linarith only [h,width_pos n] : 1/2-width n/2 ≤ x),abs_zero]
    exact le_trans (by norm_num) h4

theorem support_mass_compact25 (hl : 0 < Real.log X) (ht : 0 < t) (ht' : 5*t ≤ Four.width n)
    (hw : 2 ≤ Four.width n * Real.log X) :
    -harm (Real.log X) X ∅ (fun x => -|deriv (quotientStep (approximant n) t) x|) 0 ≤
      65*Real.log X := by
  have hp := Four.width_pos n
  have hc := ((compact_second25 n).quotient ht).down
  apply (sector (a:=1/2-2*Four.width n) (b:=1/2-Four.width n/2)
    hl (by linarith only [Four.width_le n]) (by linarith only [hp])
    hc.nn hc.bound (support ht ht')).trans
  rw [compactBound25,div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [hw]

theorem shifted_compact25 (hw : Window X (pre X)) (hz : Sized X 1)
    (ht : 0 < t) (ht' : t ≤ r) (hr : 0 < r) (hr' : 5*r ≤ Four.width n)
    (h : SmoothCost 7 K (approximant n)) (hb : 132*K ≤ Real.log (pre X))
    (hL : 2 ≤ Four.width n*Real.log X) :
    Test.norm X (Lane.squared (rescale 1 (quotientStep (approximant n) t))) ≤ 800/r := by
  have hg := (approx_explicit n).step_end ht
  apply (norm_bound hw hz hg (h.quotient ht) ((compact_second25 n).quotient ht) hb
    (support_mass_compact25 hw.log_pos ht (by linarith only [ht',hr']) hL)).trans
  rw [le_div_iff₀ hr,compactBound25]
  have h₁ : r*(26/Four.width n) ≤ 26/5 := by
    rw [← mul_div_assoc,div_le_iff₀ (Four.width_pos n)]
    linarith only [hr']
  have h₂ : r≤1/80 := by linarith only [hr',Four.width_le n]
  norm_num
  nlinarith only [h₁,h₂]

theorem plain_mass_compact25 (hlog : 1 ≤ Real.log X) :
    -harm (Real.log X) X ∅ (fun x => -|deriv (approximant n) x|) 0 ≤ 7*Real.log X := by
  have hh := harm_le (F:=fun x => -|deriv (approximant n) x|) (B:=7/2)
    (by linarith : 0<Real.log X) (by norm_num : (0:ℝ)≤0)
      (fun x hx => by simpa only [abs_neg,abs_abs] using (compact_first25 n).down.bound x hx) X ∅
  have hm : mass X ∅ ≤ 1+Real.log X := by
    rw [mass,avoid_empty,← harmNum_sum]
    exact (harmNum_bounds X).2
  exact (neg_le_abs _).trans (hh.trans (by linarith only [hm,hlog]))

theorem plain_norm_compact25 (hw : Window X (pre X)) (hz : Sized X 1)
    (h : SmoothCost 7 K (approximant n)) (hb : 132*K ≤ Real.log (pre X)) :
    Test.norm X (Lane.squared (rescale 1 (approximant n))) ≤ 432 := by
  have hh : 1 ≤ Real.log X := by simpa using hz.large
  exact (norm_bound hw hz (approx_explicit n).ends h.shorten (compact_first25 n) hb
    (plain_mass_compact25 (n:=n) hh)).trans (by norm_num)

#print axioms compact_second25
#print axioms shifted_compact25
#print axioms plain_norm_compact25
end EHReflect.Resolution.Localize
