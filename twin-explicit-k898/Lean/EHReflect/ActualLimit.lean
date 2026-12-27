import EHReflect.ActualEstimate
import EHReflect.RatioLimit

/-! The same marked normalizing factor works for every fixed short
test. The test itself may vary along the sequence. -/
noncomputable section
namespace EHReflect.Arithmetic.Test
open Short Filter Topology

variable {ι : Type*} {u : Filter ι} {S : ι → ℕ}
    {o : Mode} {k : ℕ} {δ M a : ℝ} {J : ι → Test} {K : ι → Finset ℕ}

theorem observe_limit (he : OrdinaryEH) (ho : o.Allowed) (hd : 0 < δ)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u, GoodBase (S i))
    (ht : ∀ᶠ i in u, (J i).ShortTest o (S i) k (K i) δ M)
    (hv : Tendsto (fun i => (J i).value (S i) k (K i)) u (𝓝 a)) :
    Tendsto (fun i => (J i).observed o (S i) k (K i)) u (𝓝 a) := by
  have h₁ := ((ho.ratio_limit he).comp hS).mul hv
  rw [one_mul] at h₁
  have h₂ := ((totalRapid he δ k).to_zero.comp hS).const_mul M
  rw [mul_zero] at h₂
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht,hX,hS.eventually (ho.stage hd),Metric.tendsto_nhds.mp h₁ _ (half_pos hε),
    h₂.eventually (gt_mem_nhds (half_pos hε))] with i hi hx hr ha hb
  rw [Real.dist_eq]
  rw [Real.dist_eq] at ha
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add ((hi.estimate (hr hx)).trans_lt hb) ha).trans_eq
    (add_halves ε))

#print axioms observe_limit
end EHReflect.Arithmetic.Test
