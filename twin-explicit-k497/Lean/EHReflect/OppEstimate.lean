import EHReflect.OppGap

/-! Take a signed limit for tests supported on the exchanged column. -/
noncomputable section
namespace EHReflect.Arithmetic.Test
open Short Limit Finset Filter Topology MeasureTheory Moments
open scoped ContDiff

variable {ι : Type*} {u : Filter ι} {S : ι → ℕ}
    {o : Mode} {k : ℕ} {δ M a : ℝ} {J : ι → Test} {K : ι → Finset ℕ}

theorem flipped_limit_at_level (he : EHAt (stride δ)) (ho : o.Allowed) (hd : 0 < δ)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u, GoodBase (S i))
    (ht : ∀ᶠ i in u, (J i).ShortTest o (S i) k (K i) δ M)
    (hv : Tendsto (fun i => (J i).value (S i) k (K i)) u (𝓝 a)) :
    Tendsto (fun i => (J i).flipObserved o (S i) k (K i)) u (𝓝 a) := by
  have h₁ := ((ho.ratio_limit_at_level he).comp hS).mul hv
  rw [one_mul] at h₁
  have h₂ := ((totalRapid_at_level he k).to_zero.comp hS).const_mul M
  rw [mul_zero] at h₂
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht,hX,hS.eventually (ho.stage hd),Metric.tendsto_nhds.mp h₁ _ (half_pos hε),
    h₂.eventually (gt_mem_nhds (half_pos hε))] with i hi hx hr ha hb
  rw [Real.dist_eq]
  rw [Real.dist_eq] at ha
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add ((hi.flip_estimate (hr hx)).trans_lt hb) ha).trans_eq
    (add_halves ε))


#print axioms flipped_limit_at_level
end EHReflect.Arithmetic.Test
