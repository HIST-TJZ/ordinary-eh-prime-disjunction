import EHReflect.ActualLimit

/-! Transfer an arbitrary upper model to the actual sums. The
progression estimate is required only on the tested side. -/
noncomputable section
namespace EHReflect.Arithmetic.Test
open Short Filter Topology

variable {ι : Type*} {u : Filter ι} {S : ι → ℕ} {H : ι → ℝ}
    {o : Mode} {k : ℕ} {δ M a ε : ℝ} {J : ι → Test} {K : ι → Finset ℕ}

theorem observe_upper (he : OrdinaryEH) (ho : o.Allowed) (hd : 0 < δ)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u, GoodBase (S i))
    (ht : ∀ᶠ i in u, (J i).ShortTest o (S i) k (K i) δ M)
    (hb : ∀ᶠ i in u, (J i).value (S i) k (K i) ≤ H i)
    (hv : Tendsto H u (𝓝 a)) (hε : 0 < ε) :
    ∀ᶠ i in u, (J i).observed o (S i) k (K i) ≤ a+ε := by
  have h₁ := ((ho.ratio_limit he).comp hS).mul hv
  rw [one_mul] at h₁
  have h₂ := ((totalRapid he δ k).to_zero.comp hS).const_mul M
  rw [mul_zero] at h₂
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  filter_upwards [ht,hX,hS.eventually (ho.stage hd),hb,
    h₃.eventually (gt_mem_nhds (lt_add_of_pos_right a hε))] with i hi hx hr hu ha
  have hh := (abs_le.mp (hi.estimate (hr hx))).2
  exact le_trans ((sub_le_iff_le_add'.mp hh).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hu (ho.ratio_nn _)) _)) ha.le

#print axioms observe_upper
end EHReflect.Arithmetic.Test
