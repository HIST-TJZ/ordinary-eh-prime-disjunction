import EHReflect.MassRows
import EHReflect.VagueDom

/-! Support of the positive vague limit, obtained from local estimates
on the very same finite rows. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set CompactlySupported

variable {X ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β X}

def Holds (r : Row β X) (p : X → Prop) : Prop :=
  ∀ b ∈ r.tab, r.w b ≠ 0 → p (r.point b)

theorem Holds.zero {r : Row β X} {p : X → Prop} (h : Holds r p)
    {U : Set X} (he : ∀ x ∈ U, ¬ p x) : r.mass U = 0 := by
  apply Finset.sum_eq_zero
  intro b hb
  by_cases hw : r.w b = 0
  · exact mul_eq_zero_of_left hw _
  exact mul_eq_zero_of_right _ (indicator_of_not_mem (fun hx => he _ hx (h b hb hw)) _)

variable [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [μ.Regular]

theorem Vague.zero (hv : Vague u (fun i => (R i).eval) μ)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos) {U : Set X} (ho : IsOpen U)
    (h : ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in (u : Filter ι), (R i).mass (K ∩ U) ≤ ε) : μ U = 0 := by
  apply no_mass ho
  intro f hf h₀
  by_contra! hn
  obtain ⟨i,hi,h₁,h₂⟩ := (hp.and ((h (tsupport f) f.hasCompactSupport _
    (half_pos hn)).and ((hv f).eventually (lt_mem_nhds (half_lt_self hn))))).exists
  apply (not_le.mpr h₂)
  apply le_trans _ h₁
  apply Row.mono hi
  intro j _
  generalize (R i).point j = x
  by_cases hx : x ∈ tsupport f ∩ U
  · rw [indicator_of_mem hx]
    exact (hf x).2
  rw [indicator_of_not_mem hx]
  exact le_of_not_gt fun h => hx ⟨subset_tsupport _ h.ne',
    by_contra fun hn => h.ne' (h₀ x hn)⟩

theorem Vague.closed (hv : Vague u (fun i => (R i).eval) μ)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos) {p : X → Prop}
    (hc : IsClosed {x | p x}) (h : ∀ᶠ i in (u : Filter ι), Holds (R i) p) :
    ∀ᵐ x ∂μ, p x := by
  apply hv.zero hp hc.isOpen_compl
  intro K _ ε he
  exact h.mono fun _ hi => (hi.zero (fun _ hx => hx.2)).le.trans he.le

theorem Vague.fixed (hv : Vague u (fun i => (R i).eval) μ)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos) {f : X → ℝ} {a : ℝ}
    (hc : Continuous f)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (u : Filter ι), Holds (R i) (fun x => |f x-a| ≤ ε)) :
    ∀ᵐ x ∂μ, f x = a := by
  have he (n : ℕ) : ∀ᵐ x ∂μ, |f x-a| ≤ 1/((n:ℝ)+1) :=
    hv.closed hp (isClosed_le (hc.sub continuous_const).abs continuous_const) (h _ (by positivity))
  filter_upwards [ae_all_iff.mpr he] with x hx
  have hz : |f x-a| ≤ 0 :=
    ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hx)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

#print axioms Vague.fixed
#print axioms Vague.zero
end EHReflect.Limit
