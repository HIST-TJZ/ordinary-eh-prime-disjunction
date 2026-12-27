import EHReflect.K497Pulse
import EHReflect.LevelPrimeQuadrature
import Mathlib.Analysis.SpecialFunctions.Integrals
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace EHReflect.Resolution.K497Integration.Rate
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four

theorem mass_eq_integral {X : ℕ} {a : ℝ} (hl : 0<Real.log X) (ha : 0<a) :
    (∑ p∈points X a, (1/(p:ℝ))*pulse X a p) = 1+PrimeBand.integral X 0 a (fun t=>t/a^2) := by
  have hn : 1 ∉ upto X a := fun h => (prime_large X (pre X) 1 (upto_mem.mp h).1).ne_one rfl
  have hc : PrimeBand.cut X 0 a = upto X a := by
    ext p
    rw [PrimeBand.cut_mem,upto_mem]
    constructor
    · intro h; exact ⟨h.1,h.2.2⟩
    · intro h; exact ⟨h.1,(coord_range hl h.1).1,h.2⟩
  rw [points,sum_insert hn,PrimeBand.integral,hc,pulse,if_pos rfl,Nat.cast_one,div_one,one_mul]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [pulse,if_neg (prime_large X (pre X) p (upto_mem.mp hp).1).ne_one]
  unfold primeWt
  ring

theorem mass_event_fixed {L : ℕ} (he : EHAt L) {a : ℝ} (ha : 0<a) (ha' : a≤1) :
    ∀ᶠ X : ℕ in atTop, (∑ p∈points X a, (1/(p:ℝ))*pulse X a p)≤151/100 := by
  have ht := PrimeBand.limit_at_level he (g:=fun t:ℝ=>t/a^2) (continuous_id.div_const _) (by norm_num : (0:ℝ)≤0) ha' ha.le
  have hInt : (∫ t in (0:ℝ)..a,t/a^2) = 1/2 := by
    rw [intervalIntegral.integral_div,integral_id]
    field_simp [ha.ne']
    <;> ring
  rw [hInt] at ht
  filter_upwards [window_eventual,ht.eventually (gt_mem_nhds (show (1/2:ℝ)<51/100 by norm_num))] with X hw hx
  rw [mass_eq_integral hw.log_pos ha]
  linarith


-- Compare every nonempty shrinking band to a full prime sum at its own cutoff.
theorem pre_mono_pos {Y X : ℕ} (hy : 0<Y) (hYX : Y≤X) : pre Y≤pre X := by
  unfold pre depth
  apply Nat.pow_le_pow_right (by decide : 0<2)
  exact Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.floor_mono (Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast hYX))))

theorem mass_uniform {L : ℕ} (he : EHAt L) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℝ, 0<a → a≤1 →
      (∑ p∈points X a,(1/(p:ℝ))*pulse X a p)≤151/100 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (mass_event_fixed he (a:=1) (by norm_num) (by norm_num))
  filter_upwards [window_eventual,pre_log_top.eventually (eventually_ge_atTop (Real.log ((max N 2:ℕ):ℝ)))] with X hw hpre a ha ha'
  have hpre' : max N 2 ≤ pre X := by
    have hm : (0:ℝ)<(max N 2:ℕ) := by exact_mod_cast (show 0<max N 2 by omega)
    have hp : (0:ℝ)<pre X := by exact_mod_cast pre_pos X
    exact_mod_cast (Real.log_le_log_iff hm hp).mp hpre
  by_cases hempty : upto X a = ∅
  · simp [points,hempty,pulse]
    norm_num
  let Y := threshold X a
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hempty
  have hpY : p≤Y := (threshold_mem (prime_large X (pre X) p (upto_mem.mp hp).1).pos hw.log_pos).mpr (upto_mem.mp hp).2
  have hpP : pre X<p := (large_mem.mp (upto_mem.mp hp).1).2.2
  have hY2 : 2≤Y := by omega
  have hYpos : 0<Y := by omega
  have hxpos : 0<X := (pre_pos X).trans_le hw.le
  have hyX : Y≤X := threshold_le ha' (by omega : 0<X)
  have hylog : 0<Real.log Y := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hsub : points X a ⊆ points Y 1 := by
    apply Finset.insert_subset_insert
    intro q hq
    obtain ⟨hqp,hqc⟩ := upto_mem.mp hq
    obtain ⟨hprime,_,hlarge⟩ := large_mem.mp hqp
    have hqY : q≤Y := (threshold_mem hprime.pos hw.log_pos).mpr hqc
    have hnew : q∈primes Y := large_mem.mpr ⟨hprime,hqY,(pre_mono_pos hYpos hyX).trans_lt hlarge⟩
    exact upto_mem.mpr ⟨hnew,(coord_range hylog hnew).2⟩
  have hcomp : ∀ q∈points X a, (1/(q:ℝ))*pulse X a q ≤ (1/(q:ℝ))*pulse Y 1 q := by
    intro q hq
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hq1 : q=1
    · simp [pulse,hq1]
    rw [pulse,if_neg hq1,pulse,if_neg hq1,div_one]
    apply pow_le_pow_left₀ (div_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) ha.le) _ 2
    unfold coord part
    have hlog := (threshold_log X ha.le).1
    rw [div_div,mul_comm (Real.log X) a]
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg q) hylog hlog
  have hnY : N≤Y := by omega
  calc
    _ ≤ ∑ q∈points X a,(1/(q:ℝ))*pulse Y 1 q := sum_le_sum hcomp
    _ ≤ ∑ q∈points Y 1,(1/(q:ℝ))*pulse Y 1 q := sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => mul_nonneg (by positivity) (pulse_nn _ _ _)
    _ ≤ _ := hN Y hnY

#print axioms mass_eq_integral
#print axioms mass_event_fixed
#print axioms mass_uniform
end EHReflect.Resolution.K497Integration.Rate
