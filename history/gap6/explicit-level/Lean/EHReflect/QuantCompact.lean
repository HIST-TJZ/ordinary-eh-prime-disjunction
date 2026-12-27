import EHReflect.QuantTrim

/-! Projection of trimmed finite rows, and a one-sided finite obstruction
at any two chosen test profiles. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology MeasureTheory Limit Four Set Finset

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {ρ P M H : ℝ} {μ : Measure Pair}

theorem retains_closed (ρ : ℝ) : IsClosed {w | Retain ρ w} :=
  (isClosed_le continuous_const inner_cont).inter
    (((isClosed_discrete {k : ℕ | Odd k}).preimage (parts_length.comp fst_cont)).inter
     ((isClosed_discrete {k : ℕ | Odd k}).preimage (parts_length.comp snd_cont)))

theorem single_cont : Continuous single := by
  have h : Continuous (fun n : ℕ => if n = 1 then (1:ℝ) else 0) := continuous_of_discreteTopology
  exact continuous_const.mul (h.comp parts_length)

theorem retained_tight (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hret : ∀ᶠ i in (u : Filter ℕ), Holds (R i) (Retain ρ))
    (hp : ∀ᶠ i in (u : Filter ℕ), (R i).Pos)
    (h₁ : unitRows u R first) (h₂ : unitRows u R last)
    (g : Pair → ℝ) : Tight u R g := by
  apply smallRows.tight _ hp h₁ h₂
  intro ε hε
  refine ⟨ρ,hρ,hρ',?_⟩
  filter_upwards [hret] with i hi
  suffices he : (R i).eval ({w | inner w < ρ}.indicator fun w => |g w|) = 0 by
    rw [he]
    exact hε.le
  apply sum_eq_zero
  intro k hk
  by_cases hw : (R i).w k = 0
  · rw [hw,zero_mul]
  have hx := (hi k hk hw).1
  rw [indicator_of_not_mem (show (R i).point k ∉ {w | inner w < ρ} from not_lt.mpr hx),mul_zero]

theorem retained_bound (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hret : ∀ᶠ i in (u : Filter ℕ), Holds (R i) (Retain ρ))
    (hp : ∀ᶠ i in (u : Filter ℕ), (R i).Pos)
    (hn : ∀ᶠ i in (u : Filter ℕ), Holds (R i) noAtoms)
    (h₁ : unitRows u R first) (h₂ : unitRows u R last)
    (ha : OpenRows u R first last P) (hc : OpenRows u R last first P)
    (hm : GainCost M) (hP : 0 ≤ P)
    (j k : ℕ) (hy : FourthTest (Q (approximant k)) H)
    {L : ℝ} (hL : ∀ᶠ i in (u : Filter ℕ), L ≤ (R i).eval (mixed j k)) :
    L ≤ charge P M H j + charge P M 1 k := by
  obtain ⟨μ,hμ,hv⟩ := ha.limit hp
  haveI : μ.Regular := hμ
  have hs := hv.fixed hp (List.continuous_sum.comp fst_cont) h₁
  have hs' := hv.fixed hp (List.continuous_sum.comp snd_cont) h₂
  have hp₁ := ha.projection hp hv fst_cont snd_cont hP
    ((hs.and hs').mono fun w hw => ⟨⟨w.1.2,hw.1⟩,⟨w.2.2,hw.2⟩⟩)
  have hp₂ := hc.projection hp hv snd_cont fst_cont hP
    ((hs.and hs').mono fun w hw => ⟨⟨w.2.2,hw.2⟩,⟨w.1.2,hw.1⟩⟩)
  have hodd : ∀ᵐ w ∂μ, (first w).sum = 1 ∧ Odd (first w).length ∧
                       (last w).sum = 1 ∧ Odd (last w).length := by
    filter_upwards [hs,hs',hv.closed hp (retains_closed ρ) hret] with w h h' ho
    exact ⟨h,ho.2.1,h',ho.2.2⟩
  have ht := retained_tight hρ hρ' hret hp h₁ h₂
  have hi {g : Pair → ℝ} (hg : Continuous g) : Integrable g μ :=
    integrable_of_rows hg hp hv ((ht g).bounded hg hp hv)
  have hb := charge_pair hm hP fst_cont.measurable snd_cont.measurable hp₁ hp₂ hodd
    (hv.closed hp noAtoms_closed hn) j k hy (fun n => hi (mixed_cont n k))
    (fun n => hi (((Q_cont (Four.profile_smooth (Four.width n)).continuous).comp snd_cont).mul
      (single_cont.comp fst_cont)))
  have htk := ht (mixed j k)
  obtain ⟨C,hC⟩ := htk.bounded (mixed_cont j k) hp hv
  have hl := bounded_real (f := fun i => (R i).eval (mixed j k)) (u := u)
    ⟨C,(hp.and hC).mono fun i h => (Row.abs_le h.1 (fun _ _ => le_refl _)).trans h.2⟩
  have he := htk.transfer (mixed_cont j k) hp hv hl
  exact (ge_of_tendsto hl hL).trans (he.symm.le.trans ((le_abs_self _).trans hb))

#print axioms retained_bound
end EHReflect.Resolution
