import EHReflect.CrossCheck

/-! A fixed level already implies all prime quadratures through modulus one. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Filter Topology

theorem theta_linear_at_level {L : ℕ} (he : EHAt L) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, |theta Y - Y| ≤ ε * Y + C := by
  obtain ⟨B,hb,h⟩ := he.chebyshev 1
  have ht : ∀ᶠ Y : ℕ in atTop, |theta Y - Y| ≤ ε * Y := by
    filter_upwards [h,(log_top.const_mul_atTop hε).eventually (eventually_ge_atTop B),
      log_top.eventually (eventually_gt_atTop 0)] with Y h₁ h₂ h₃
    rw [pow_one] at h₁
    apply le_of_mul_le_mul_right _ h₃
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) Y)]
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  let C := ∑ i ∈ range N, |theta i - i|
  have hc : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C,hc,fun Y => ?_⟩
  rcases lt_or_ge Y N with hY|hY
  · exact (single_le_sum (f:=fun i : ℕ => |theta i - i|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr hY)).trans (le_add_of_nonneg_left (by positivity))
  · exact (hN Y hY).trans (le_add_of_nonneg_right hc)

theorem mertens_linear_at_level {L : ℕ} (he : EHAt L) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, |mertens Y - Real.log Y| ≤ ε * Real.log Y + C := by
  obtain ⟨B,hb,h⟩ := theta_linear_at_level he hε
  refine ⟨B+ε+1,by positivity,fun Y => ?_⟩
  have hh := abel_dom h Y
  rw [abel_theta,abel_affine] at hh
  obtain ⟨ha,hb'⟩ := harmNum_bounds Y
  refine (abs_sub_le _ (harmNum Y) _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  unfold logOne at hb'
  linarith only [hb',hh,mul_le_mul_of_nonneg_left hb' hε.le]

theorem mertens_log_at_level {L : ℕ} (he : EHAt L) :
    Tendsto (fun Y : ℕ => mertens Y/Real.log Y) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B,_,h⟩ := mertens_linear_at_level he (half_pos hε)
  filter_upwards [log_top.eventually (eventually_gt_atTop 0),
    (log_top.const_mul_atTop (half_pos hε)).eventually (eventually_gt_atTop B)] with Y hl hb
  rw [Real.dist_eq,div_sub_one hl.ne',abs_div,abs_of_pos hl,div_lt_iff₀ hl]
  linarith only [h Y,hb]

#print axioms mertens_log_at_level
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic
open Short Finset Filter Topology
variable {X p : ℕ} {a : ℝ}

theorem threshold_limit_at_level {L : ℕ} (he : EHAt L) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Tendsto (fun X : ℕ => mertens (threshold X a)/Real.log X) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B,_,hb⟩ := mertens_linear_at_level he (half_pos hε)
  filter_upwards [log_top.eventually (eventually_gt_atTop 0),
    (log_top.const_mul_atTop (half_pos hε)).eventually
      (eventually_gt_atTop (B+Real.log 2))] with X hl hu
  rw [Real.dist_eq,show mertens (threshold X a) / Real.log X - a =
    (mertens (threshold X a) - a*Real.log X) / Real.log X by field_simp; ring,abs_div,abs_of_pos hl,div_lt_iff₀ hl]
  obtain ⟨h₁,h₂⟩ := threshold_log X ha
  have h₃ := h₁.trans (mul_le_of_le_one_left hl.le ha')
  refine (abs_sub_le _ (Real.log (threshold X a)) _).trans_lt ?_
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith only [hu,hb (threshold X a),h₂,mul_le_mul_of_nonneg_left h₃ (half_pos hε).le]

#print axioms threshold_limit_at_level
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic
open Short Finset Filter Topology
variable {X p : ℕ} {a : ℝ}

theorem pre_negligible_at_level {L : ℕ} (he : EHAt L) :
    Tendsto (fun X => mertens (pre X)/Real.log X) atTop (𝓝 0) := by
  have ha : Tendsto pre atTop atTop := by
    unfold pre
    exact tendsto_atTop_mono (fun X => (show depth X < 2^depth X from Nat.lt_two_pow_self).le) depth_top
  have hh := ((mertens_log_at_level he).comp ha).mul pre_ratio
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [window_eventual] with X h
  dsimp only [Function.comp_apply]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (zero_lt_one.trans_le h.lower).ne']

theorem cum_limit_at_level {L : ℕ} (he : EHAt L) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Tendsto (fun X => cum X a) atTop (𝓝 a) := by
  rcases ha.eq_or_lt with rfl|h
  · apply tendsto_const_nhds.congr'
    filter_upwards [window_eventual] with X hw
    have hh : upto X 0 = ∅ := eq_empty_of_forall_not_mem fun p hp =>
      (not_le_of_gt (coord_range hw.log_pos (mem_filter.mp hp).1).1) (mem_filter.mp hp).2
    simp [cum,hh]
  have ht := (threshold_limit_at_level he h.le ha').sub (pre_negligible_at_level he)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [window_eventual,pre_ratio.eventually (gt_mem_nhds h)] with X hw hp
  have hd : Disjoint (upto X a) (Short.below (pre X)) := disjoint_left.mpr fun p h₁ h₂ =>
    (not_le_of_gt (large_mem.mp (mem_filter.mp h₁).1).2.2) (below_mem.mp h₂).2
  rw [← wt_below,← wt_below,← upto_union hw.log_pos ha' hp.le,sum_union hd,
    add_sub_cancel_right]
  rfl

#print axioms cum_limit_at_level
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic
namespace PrimeBand
open Short Finset Filter Topology
variable {a b c : ℝ} {X p : ℕ}

theorem mass_limit_at_level {L : ℕ} (he : EHAt L) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    Tendsto (fun X => mass X a b) atTop (𝓝 (b-a)) := by
  simp_rw [mass_eq _ hab]
  exact (cum_limit_at_level he (ha.trans hab) hb).sub (cum_limit_at_level he ha (hab.trans hb))

#print axioms mass_limit_at_level
end PrimeBand
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic.PrimeBand
open Filter Topology Set MeasureTheory
variable {a b c ε η : ℝ}
variable {α : Type*} [TopologicalSpace α] {K : Set α} {f : α → ℝ → ℝ}

theorem approx_of_small_at_level {L : ℕ} (he : EHAt L) (hf : Continuous (Function.uncurry f))
    (hk : IsCompact K) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (h : ∀ u ∈ K, ∀ x ∈ Set.Ioc a b, |f u x - f u a| ≤ ε/2) :
    Approx K f ε a b := by
  obtain ⟨C,hc⟩ := hk.exists_bound_of_continuousOn
    (show Continuous (fun u => f u a) from hf.comp (continuous_id.prodMk continuous_const)).continuousOn
  have ht := mass_limit_at_level he ha hb hab
  have hd : Tendsto (fun X => mass X a b * (ε/2) + |mass X a b - (b-a)| * C +
      (b-a)*(ε/2)) atTop (𝓝 (ε*(b-a))) := by
    convert (((ht.mul_const (ε/2)).add ((ht.sub_const (b-a)).abs.mul_const C)).add_const
      ((b-a)*(ε/2))) using 2
    simp only [sub_self,abs_zero,zero_mul]
    ring
  intro η hη
  filter_upwards [hd.eventually (gt_mem_nhds (lt_add_of_pos_right (ε*(b-a)) hη))] with X hx
  intro u hu
  have hi : Continuous (f u) := hf.comp (continuous_const.prodMk continuous_id)
  have hu' : |f u a| ≤ C := by simpa using hc u hu
  refine (abs_sub_le _ ((b-a)*f u a) _).trans ?_
  refine (add_le_add ((abs_sub_le _ (mass X a b*f u a) _).trans
    (add_le_add (oscillation (h u hu) X) ?_))
    (show |(b-a)*f u a - (∫ x in a..b, f u x)| ≤ (b-a)*(ε/2)
      by rw [abs_sub_comm]; exact integral_osc hi hab (h u hu))).trans hx.le
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hu' (abs_nonneg _)

#print axioms approx_of_small_at_level
end EHReflect.Arithmetic.PrimeBand

namespace EHReflect.Arithmetic.PrimeBand
open Filter Topology Set MeasureTheory TopologicalSpace
variable {α : Type*} [TopologicalSpace α] [MetrizableSpace α] {K : Set α} {f : α → ℝ → ℝ}
    {a b ε : ℝ}

theorem approx_all_at_level {L : ℕ} (he : EHAt L) (hf : Continuous (Function.uncurry f))
    (hk : IsCompact K) (hε : 0 < ε) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    Approx K f ε a b := by
  letI : MetricSpace α := metrizableSpaceMetric α
  have hh := (hk.prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ,hd,ht⟩ := Metric.uniformContinuousOn_iff.mp hh _ (half_pos hε)
  have go (n : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v)
      (hl : v-u ≤ n*(δ/2)) : Approx K f ε u v := by
    induction n generalizing u v with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hl
      have he : v = u := by linarith
      subst v
      intro η hη
      exact Eventually.of_forall fun X y _ => by
        have hc : cut X u u = ∅ := by simp [cut]
        simpa [integral,hc] using hη.le
    | succ n ih =>
      let w := min (u+δ/2) v
      have hw : u ≤ w := le_min (by linarith) huv
      have hw' : w ≤ v := min_le_right _ _
      have hw'' : w ≤ u+δ/2 := min_le_left _ _
      apply Approx.join hf hw hw'
      · apply approx_of_small_at_level he hf hk hu (hw'.trans hv) hw
        intro y hy x hx
        have hx' := hx.1
        have hx'' := hx.2
        have hd' : dist (y,x) (y,u) < δ := by
          rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_pos (sub_pos.mpr hx')]
          exact max_lt hd (by linarith)
        have hz := ht (y,x) (show (y,x) ∈ K ×ˢ Icc 0 1 from
          ⟨hy,hu.trans hx'.le,hx''.trans (hw'.trans hv)⟩) (y,u)
          ⟨hy,hu,huv.trans hv⟩ hd'
        simpa only [Function.uncurry_apply_pair,Real.dist_eq] using hz.le
      · apply ih w v (hu.trans hw) hv hw'
        rw [Nat.cast_succ] at hl
        unfold w
        rcases min_choice (u+δ/2) v with e|e <;> rw [e] <;> nlinarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(δ/2))
  exact go n a b ha hb hab ((div_lt_iff₀ (half_pos hd)).mp hn).le

theorem uniform_at_level {L : ℕ} (he : EHAt L) (hf : Continuous (Function.uncurry f))
    (hk : IsCompact K) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ u ∈ K, |integral X a b (f u) - (∫ x in a..b, f u x)| ≤ ε := by
  filter_upwards [approx_all_at_level he hf hk (half_pos hε) ha hb hab _ (half_pos hε)] with X h
  exact fun y hy => (h y hy).trans (by nlinarith)

theorem limit_at_level {L : ℕ} (he : EHAt L) {g : ℝ → ℝ} (hg : Continuous g)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    Tendsto (fun X => integral X a b g) atTop (𝓝 (∫ x in a..b, g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [uniform_at_level he (f:=fun _ : ℝ => g) (hg.comp continuous_snd)
    (isCompact_singleton (x:=(0:ℝ))) ha hb hab (half_pos hε)] with X h
  rw [Real.dist_eq]
  exact (h 0 rfl).trans_lt (half_lt_self hε)

#print axioms limit_at_level
end EHReflect.Arithmetic.PrimeBand
