import EHReflect.OneProbe

/-! Only one level is required for a fixed positive support gap. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset Filter Topology
variable {o : Mode} {X m q Y : ℕ} {δ : ℝ}

theorem ordinary_band_at_level {δ : ℝ} (he : EHAt (stride δ)) (j : ℕ) :
    Rapid (bandCost (stride δ) j) := bandCost_rapid he j

#print axioms ordinary_band_at_level
end EHReflect.Arithmetic.Mode

namespace EHReflect.Arithmetic.Mode
open Short Finset

theorem ordinary_model_at_level {δ : ℝ} (he : EHAt (stride δ)) (j : ℕ) :
    Rapid (modelCost δ j) :=
  (ordinary_band_at_level he j).plus ((Slow.log.times Rapid.preInv).mul (Slow.log.pow _))
variable {α : Type*} {I : Finset α} {U V : α → Finset ℕ} {X m j : ℕ} {o : Mode} {δ : ℝ}

#print axioms ordinary_model_at_level
end EHReflect.Arithmetic.Mode

namespace EHReflect.Arithmetic.Pack
open Short Finset Classical
variable {α : Type*} {P : Pack α} {o : Mode} {X m j : ℕ} {B M δ : ℝ}
    {a : α → ℝ} {U V : α → Finset ℕ}

theorem payRapid_at_level {δ : ℝ} (he : EHAt (stride δ)) {f : Scale} (h : Slow f) (j : ℕ) :
    Rapid (fun X => payCost δ j X (f X)) :=
  (Mode.ordinary_model_at_level he j).plus (dropRapid h)

#print axioms payRapid_at_level
end EHReflect.Arithmetic.Pack

namespace EHReflect.Arithmetic.Test
open Short Finset Pack Opened

theorem costRapid_at_level {δ : ℝ} (he : EHAt (stride δ)) (k : ℕ) : Rapid (cost δ k) :=
  payRapid_at_level he (total_slow k) _
variable {o : Mode} {δ M : ℝ} {X m k : ℕ} {K : Finset ℕ} {J : Test}

#print axioms costRapid_at_level
end EHReflect.Arithmetic.Test

namespace EHReflect.Arithmetic.Test
open Short Filter

theorem totalRapid_at_level {δ : ℝ} (he : EHAt (stride δ)) (k : ℕ) : Rapid (totalError δ k) :=
  (((Slow.constant 3).mul Slow.log).times
    ((rejectRapid _).plus (costRapid_at_level he k))).mul scaleBudget_slow
variable {o : Mode} {X k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test}

#print axioms totalRapid_at_level
end EHReflect.Arithmetic.Test

namespace EHReflect.Arithmetic.Test
open Short Filter Topology
variable {ι : Type*} {u : Filter ι} {S : ι → ℕ}
    {o : Mode} {k : ℕ} {δ M a : ℝ} {J : ι → Test} {K : ι → Finset ℕ}

theorem observe_limit_at_level (he : EHAt (stride δ)) (ho : o.Allowed) (hd : 0 < δ)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u, GoodBase (S i))
    (ht : ∀ᶠ i in u, (J i).ShortTest o (S i) k (K i) δ M)
    (hv : Tendsto (fun i => (J i).value (S i) k (K i)) u (𝓝 a)) :
    Tendsto (fun i => (J i).observed o (S i) k (K i)) u (𝓝 a) := by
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
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add ((hi.estimate (hr hx)).trans_lt hb) ha).trans_eq
    (add_halves ε))

#print axioms observe_limit_at_level
end EHReflect.Arithmetic.Test

namespace EHReflect.Arithmetic.Test
open Short Filter Topology
variable {ι : Type*} {u : Filter ι} {S : ι → ℕ} {H : ι → ℝ}
    {o : Mode} {k : ℕ} {δ M a ε : ℝ} {J : ι → Test} {K : ι → Finset ℕ}

theorem observe_upper_at_level (he : EHAt (stride δ)) (ho : o.Allowed) (hd : 0 < δ)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u, GoodBase (S i))
    (ht : ∀ᶠ i in u, (J i).ShortTest o (S i) k (K i) δ M)
    (hb : ∀ᶠ i in u, (J i).value (S i) k (K i) ≤ H i)
    (hv : Tendsto H u (𝓝 a)) (hε : 0 < ε) :
    ∀ᶠ i in u, (J i).observed o (S i) k (K i) ≤ a+ε := by
  have h₁ := ((ho.ratio_limit_at_level he).comp hS).mul hv
  rw [one_mul] at h₁
  have h₂ := ((totalRapid_at_level he k).to_zero.comp hS).const_mul M
  rw [mul_zero] at h₂
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  filter_upwards [ht,hX,hS.eventually (ho.stage hd),hb,
    h₃.eventually (gt_mem_nhds (lt_add_of_pos_right a hε))] with i hi hx hr hu ha
  have hh := (abs_le.mp (hi.estimate (hr hx))).2
  exact le_trans ((sub_le_iff_le_add'.mp hh).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hu (ho.ratio_nn _)) _)) ha.le

#print axioms observe_upper_at_level
end EHReflect.Arithmetic.Test
