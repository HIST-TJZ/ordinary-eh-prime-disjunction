import EHReflect.BandOsc

/-! Convergence against continuous tests, uniformly in a compact
parameter. This also covers half-open subintervals. -/
noncomputable section
namespace EHReflect.Arithmetic.PrimeBand
open Filter Topology Set MeasureTheory TopologicalSpace

variable {α : Type*} [TopologicalSpace α] [MetrizableSpace α] {K : Set α} {f : α → ℝ → ℝ}
    {a b ε : ℝ}

theorem approx_all (he : OrdinaryEH) (hf : Continuous (Function.uncurry f))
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
      · apply approx_of_small he hf hk hu (hw'.trans hv) hw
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

theorem uniform (he : OrdinaryEH) (hf : Continuous (Function.uncurry f))
    (hk : IsCompact K) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ u ∈ K, |integral X a b (f u) - (∫ x in a..b, f u x)| ≤ ε := by
  filter_upwards [approx_all he hf hk (half_pos hε) ha hb hab _ (half_pos hε)] with X h
  exact fun y hy => (h y hy).trans (by nlinarith)

theorem limit (he : OrdinaryEH) {g : ℝ → ℝ} (hg : Continuous g)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    Tendsto (fun X => integral X a b g) atTop (𝓝 (∫ x in a..b, g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [uniform he (f:=fun _ : ℝ => g) (hg.comp continuous_snd)
    (isCompact_singleton (x:=(0:ℝ))) ha hb hab (half_pos hε)] with X h
  rw [Real.dist_eq]
  exact (h 0 rfl).trans_lt (half_lt_self hε)

#print axioms uniform
#print axioms limit
end EHReflect.Arithmetic.PrimeBand
