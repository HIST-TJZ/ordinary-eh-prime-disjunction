import EHReflect.MaskEuler224
import EHReflect.LevelPrimeQuadrature
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section
namespace EHReflect.Resolution.Triangle224
open Set Short Finset Arithmetic Filter Topology MeasureTheory

theorem reciprocal_cut_limit {L : ℕ} (he : EHAt L) {a b : ℝ} (ha : 0<a) (hb : b≤1) (hab : a≤b) :
    Tendsto (fun X => ∑ p∈PrimeBand.cut X a b,1/(p:ℝ)) atTop (𝓝 (Real.log (b/a))) := by
  let f : ℝ→ℝ := fun x=>(max a x)⁻¹
  have hf : Continuous f := (continuous_const.max continuous_id).inv₀ (fun x=>ne_of_gt (ha.trans_le (le_max_left _ _)))
  have ht := PrimeBand.limit_at_level he hf ha.le hb hab
  have heq : (∫ x in a..b,f x)=Real.log (b/a) := by
    calc
      _ = ∫ x in a..b,x⁻¹ := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hab] at hx
        change (max a x)⁻¹=x⁻¹
        rw [max_eq_right hx.1]
      _ = _ := integral_inv_of_pos ha (ha.trans_le hab)
  rw [heq] at ht
  apply ht.congr
  intro X
  unfold PrimeBand.integral
  apply sum_congr rfl
  intro p hp
  have hp' := (PrimeBand.cut_mem.mp hp).2.1
  unfold primeWt f
  rw [max_eq_right hp'.le,mul_assoc,mul_inv_cancel₀ (ha.trans hp').ne',mul_one]

theorem deterministic_mass_eventual {L : ℕ} (he : EHAt L) {d t : ℝ} (ht : 0<t) (ht' : (201/100:ℝ)*t≤1) :
    ∀ᶠ X : ℕ in atTop, (∑ p∈deterministic224 X d ((99/100)*t) ((201/100)*t),1/(p:ℝ))≤72/100 := by
  let a := (989/1000:ℝ)*t
  let b := (201/100:ℝ)*t
  have ha : 0<a := by unfold a; positivity
  have hab : a≤b := by unfold a b; nlinarith
  have hlim := reciprocal_cut_limit he ha ht' hab
  have hl : Real.log (b/a)<72/100 := by
    have hr : b/a=(2010:ℝ)/989 := by dsimp [a,b]; field_simp [ht.ne'] <;> ring
    change Real.log (b/a)<72/100
    rw [hr,show (2010/989:ℝ)=2*(1005/989) by norm_num,
      Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (1005/989:ℝ)≠0)]
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0<(1005/989:ℝ))
    linarith only [h,Real.log_two_lt_d9]
  filter_upwards [hlim.eventually (gt_mem_nhds hl)] with X hX
  apply le_trans _ hX.le
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp,hpa,hpb⟩ := mem_filter.mp hp
    have hprime := (mem_filter.mp hp).1
    exact PrimeBand.cut_mem.mpr ⟨hprime,by
      change a<part (Real.log X) p ∧ part (Real.log X) p≤b
      exact ⟨by unfold a; nlinarith only [hpa,ht],hpb⟩⟩
  · intros;positivity

theorem eligible_mass_eventual {L : ℕ} (he : EHAt L) {d : ℝ}
    (hd : (2:ℝ)^(-78:ℤ)≤d) (hd' : d≤49/100) :
    ∀ᶠ X : ℕ in atTop, (∑ p∈eligible224 X d,1/(p:ℝ))≤549/10 := by
  have hpos : 0<d := (by positivity : 0<(2:ℝ)^(-78:ℤ)).trans_le hd
  let a := (99/100:ℝ)*d
  have ha : 0<a := by unfold a; positivity
  have hab : a≤49/100 := by unfold a; linarith
  have hlim := reciprocal_cut_limit he ha (by norm_num : (49/100:ℝ)≤1) hab
  have hl : Real.log ((49/100)/a)<549/10 := by
    have hr : ((49/100:ℝ)/a)≤2^77 := by
      apply (div_le_iff₀ ha).mpr
      unfold a
      have h' := mul_le_mul_of_nonneg_left hd (show 0≤(2:ℝ)^77*(99/100) by positivity)
      norm_num at h' ⊢
      linarith
    have hh := Real.log_le_log (div_pos (by norm_num) ha) hr
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith only [hh,Real.log_two_lt_d9]
  filter_upwards [hlim.eventually (gt_mem_nhds hl)] with X hX
  apply le_trans _ hX.le
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp,hp1,hp2⟩ := mem_filter.mp hp
    have hlow : a<part (Real.log X) p := by unfold a; linarith only [hp1,hpos]
    exact PrimeBand.cut_mem.mpr ⟨hp,hlow,hp2.le⟩
  · intros;positivity

theorem primes_large_eventual : ∀ᶠ X : ℕ in atTop,∀ p∈primes X,(1000:ℝ)≤p := by
  filter_upwards [window_eventual,pre_log_top.eventually (eventually_ge_atTop (Real.log 1000))] with X hw hX p hp
  have ht : pre X≤p := (large_mem.mp hp).2.2.le
  have hn : (1000:ℝ)≤pre X := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<1000)]
    exact (Real.exp_le_exp.mpr hX).trans_eq (Real.exp_log (by exact_mod_cast hw.pos))
  exact hn.trans (by exact_mod_cast ht)

#print axioms reciprocal_cut_limit
#print axioms deterministic_mass_eventual
#print axioms eligible_mass_eventual
end EHReflect.Resolution.Triangle224
