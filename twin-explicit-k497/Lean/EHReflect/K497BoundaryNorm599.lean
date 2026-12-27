import EHReflect.K497ShiftActual
import EHReflect.K497QuotientEnergy
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Short SizedLimit
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

structure BoundaryNorm599 : Prop where
  narrowSecond : EHReflect.energy 1 (deriv (deriv narrow))≤599
  broadSecond : EHReflect.energy 1 (deriv (deriv broad))≤599

theorem narrowProfile599 : ∃ B,ShortProfile B 1 (7/16) narrow := by
  obtain ⟨B,hB⟩ := Four.smooth_cost narrowSmooth (show ∀ x,1<x→narrow x=0 from fun x hx=>by
    unfold narrow;apply profile_zero (by norm_num);linarith) 5
  exact ⟨B,one_pos,fun x hx=>by unfold narrow;apply profile_zero (by norm_num);linarith,hB,
    fun x hx=>by rw [rescale,div_one];unfold narrow;exact profile_zero (by norm_num) (by linarith [hx.le])⟩

theorem boundary_quotient599 {F : ℝ→ℝ} (hF : ContDiff ℝ ∞ F)
    (hz : ∀ x,1≤x→deriv (deriv F) x=0) (hE : EHReflect.energy 1 (deriv (deriv F))≤599)
    {t : ℝ} (ht : 0<t) : energy497 (quotientStep F t)≤599 := by
  obtain ⟨hd,hdd⟩ := contDiff_infty_iff_deriv.mp hF
  obtain ⟨hg,hh⟩ := contDiff_infty_iff_deriv.mp hdd
  exact (K497Integration.Rate.quotient_energy (fun x=>(hd x).hasDerivAt)
    (fun x=>(hg x).hasDerivAt) hh.continuous hz ht).trans hE

theorem narrow_quotient599 (c : BoundaryNorm599) {t : ℝ} (ht : 0<t) :
    energy497 (quotientStep narrow t)≤599 := by
  apply boundary_quotient599 narrowSmooth _ c.narrowSecond ht
  intro x hx
  apply zero_deriv_tail (b:=3/4)
  · intro y hy
    apply zero_deriv_tail (b:=7/16)
    · intro z hz
      unfold narrow
      exact profile_zero (by norm_num) (by linarith [hz.le])
    · linarith
  · linarith

theorem broad_quotient599 (c : BoundaryNorm599) {t : ℝ} (ht : 0<t) :
    energy497 (quotientStep broad t)≤599 := by
  apply boundary_quotient599 broadSmooth _ c.broadSecond ht
  intro x hx
  apply zero_deriv_tail (b:=3/4)
  · intro y hy
    apply zero_deriv_tail (b:=1/4)
    · intro z hz
      exact broadZero hz.le
    · linarith
  · linarith

theorem norm_event599 {F : ℝ→ℝ} {B w K : ℝ} (h : ShortProfile B 1 w F) (hh : SmoothCost 7 K F)
    (hE : energy497 F≤7/4) (hstep : ∀ t:ℝ,0<t→energy497 (quotientStep F t)≤599) :
    ∀ᶠ X : ℕ in atTop,∀ a : ℝ,∀ p∈points X a,
      Test.norm X ((boost X a 1 F).slot p)≤(if p=1 then 2 else 600) := by
  filter_upwards [paired_eventual497 one_pos le_rfl hh.nn (show (0:ℝ)<1/4 by norm_num),window_eventual]
    with X hX hw a p hp
  simp only [boost,tilted]
  rcases mem_insert.mp hp with rfl|ht
  · rw [if_pos rfl,if_pos rfl,Test.norm,show rescale 1 F=F by funext x;simp [rescale],
      show F=fun x=>F (x/1) by simp,Lane.squared_scaled]
    linarith only [hX F h.ends hh.shorten,hE]
  have hp' := (upto_mem.mp ht).1
  have hn := (prime_large _ _ _ hp').ne_one
  have hq := div_pos (coord_range hw.log_pos hp').1 h.pos
  rw [if_neg hn,if_neg hn,Test.norm,
    show rescale 1 (quotientStep F (coord X p/1))=fun t=>quotientStep F (coord X p/1) (t/1) from rfl,Lane.squared_scaled]
  linarith only [hX _ (h.step_end hq) (hh.quotient hq),hstep _ hq]
#print axioms narrow_quotient599
#print axioms broad_quotient599
#print axioms norm_event599
end EHReflect.Resolution.K497
