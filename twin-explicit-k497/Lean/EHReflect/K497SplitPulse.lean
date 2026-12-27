import EHReflect.K497QuotientEnergy
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace EHReflect.Resolution.K497Integration.Rate
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff
open Moments SizedLimit
variable {X p : ℕ} {B K a s w : ℝ} {F : ℝ → ℝ}

theorem split_slot_event (hs : 0<s) (hs' : s≤1) (hK : 0≤K)
    (h : ShortProfile B s w F) (hh : SmoothCost 7 K F)
    (hF : energy497 F≤2999)
    (hstep : ∀ t:ℝ, 0<t → energy497 (quotientStep F t)≤15999) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℝ, ∀ p∈points X a,
      Test.norm X ((boost X a s F).slot p)≤(if p=1 then 3000 else 16000)/s := by
  filter_upwards [paired_eventual497 hs hs' hK (show (0:ℝ)<1 by norm_num), window_eventual] with X hX hw a p hp
  simp only [boost,tilted]
  rcases mem_insert.mp hp with rfl|ht
  · rw [if_pos rfl,Test.norm,show rescale s F = fun t => F (t/s) from rfl,Lane.squared_scaled]
    simp only [if_pos rfl,if_true]
    apply (le_div_iff₀ hs).2
    linarith only [hX F h.ends hh.shorten,hF]
  have hp' := (upto_mem.mp ht).1
  have hn := (prime_large _ _ _ hp').ne_one
  have hq := div_pos (coord_range hw.log_pos hp').1 h.pos
  rw [if_neg hn,Test.norm,show rescale s (quotientStep F (coord X p/s)) = fun t => quotientStep F (coord X p/s) (t/s) from rfl,Lane.squared_scaled]
  simp only [if_neg hn]
  apply (le_div_iff₀ hs).2
  linarith only [hX _ (h.step_end hq) (hh.quotient hq),hstep _ hq]

theorem ready_split (h : ShortProfile B s w F) (hw : Window X (pre X)) (hs : Sized X s)
    (ha : 0<a)
    (hslots : ∀ p∈points X a, Test.norm X ((boost X a s F).slot p)≤(if p=1 then 3000 else 16000)/s)
    (hmass : ∑ p∈points X a, (1/(p:ℝ))*Arithmetic.pulse X a p≤151/100) :
    (boost X a s F).Ready X (B^2) (a+2*w) (pulseRate/s) := by
  have hu := boost_ready h hw hs ha
  refine ⟨hu.pts,hu.nn,hu.local_ctrl,hu.lower,?_⟩
  have hn : 1∉upto X a := fun h => (prime_large X (pre X) 1 (upto_mem.mp h).1).ne_one rfl
  have hm : ∑ p∈upto X a,(1/(p:ℝ))*Arithmetic.pulse X a p≤51/100 := by
    rw [points,sum_insert hn,Arithmetic.pulse,if_pos rfl,Nat.cast_one,div_one,one_mul] at hmass
    linarith
  have hS : (boost X a s F).amount X ≤ ∑ p∈points X a, (1/(p:ℝ))*Arithmetic.pulse X a p*((if p=1 then 3000 else 16000)/s) :=
    sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hslots p hp) (mul_nonneg (by positivity) (pulse_nn _ _ _))
  apply hS.trans
  rw [points,sum_insert hn,if_pos rfl,Arithmetic.pulse,if_pos rfl,Nat.cast_one,div_one,one_mul,one_mul]
  have ht : (∑ p∈upto X a, (1/(p:ℝ))*Arithmetic.pulse X a p*((if p=1 then 3000 else 16000)/s)) =
      (∑ p∈upto X a,(1/(p:ℝ))*Arithmetic.pulse X a p)*(16000/s) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [if_neg (prime_large X (pre X) p (upto_mem.mp hp).1).ne_one]
  rw [ht]
  apply (add_le_add_left (mul_le_mul_of_nonneg_right hm (div_nonneg (by norm_num) hs.pos.le)) _).trans
  unfold pulseRate
  have hnum : (3000:ℝ)+(51/100)*16000≤(151/100)*8330 := by norm_num
  convert div_le_div_of_nonneg_right hnum hs.pos.le using 1 <;> ring

#print axioms split_slot_event
#print axioms ready_split
end EHReflect.Resolution.K497Integration.Rate
