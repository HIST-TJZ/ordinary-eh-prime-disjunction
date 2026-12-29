import EHReflect.MirrorMain

/-! Odd-rank lists on the first side are reduced exactly. Only the second half-interval charge remains. -/
noncomputable section
namespace EHReflect.Resolution.Mirror
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {ρ P M : ℝ}

theorem retainedBound (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hret : ∀ᶠ i in (u : Filter ℕ), Holds (R i) (Retain ρ))
    (hp : ∀ᶠ i in (u : Filter ℕ), (R i).Pos)
    (hn : ∀ᶠ i in (u : Filter ℕ), Holds (R i) noAtoms)
    (h₁ : unitRows u R first) (h₂ : unitRows u R last)
    (ha : OpenRows u R first last P) (hc : OpenRows u R last first P)
    (hm : GainCost M) (hP : 0 ≤ P)
    (j k : ℕ)
    {L : ℝ} (hL : ∀ᶠ i in (u : Filter ℕ), L ≤ (R i).eval (blend j k)) :
    L ≤ charge P M 1 k := by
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
  have hb := charge_bound hm hP snd_cont.measurable fst_cont.measurable hp₂ hp₁
    (hodd.mono fun _ h => h.2.2) single_fourth
    (fun n => hi (((Q_cont (Four.profile_smooth (Four.width n)).continuous).comp snd_cont).mul
      (single_cont.comp fst_cont))) k
  have hn' := hv.closed hp noAtoms_closed hn
  have hz : (∫ w, Four.single (last w) * Four.single (first w) ∂μ) = 0 := by
    rw [← integral_zero Pair ℝ (μ := μ)]
    apply integral_congr_ae
    filter_upwards [hn'] with w hw
    by_cases hs : (first w).length = 1
    · have hne : (last w).length ≠ 1 := fun hh => hw ⟨hs,hh⟩
      simp [Four.single,rankOne,hne]
    · simp [Four.single,rankOne,hs]
  have hpair : (∫ w, Q (approximant k) (last w) * Four.single (first w) ∂μ) =
      ∫ w, blend j k w ∂μ := by
    apply integral_congr_ae
    filter_upwards [hodd] with w hw
    rw [blend,symOdd _ _ hw.1 hw.2.1,mul_comm]
  rw [hz,sub_zero,hpair] at hb
  have htk := ht (blend j k)
  obtain ⟨C,hC⟩ := htk.bounded (blendCont j k) hp hv
  have hl := bounded_real (f := fun i => (R i).eval (blend j k)) (u := u)
    ⟨C,(hp.and hC).mono fun i h => (Row.abs_le h.1 (fun _ _ => le_refl _)).trans h.2⟩
  have he := htk.transfer (blendCont j k) hp hv hl
  exact (ge_of_tendsto hl hL).trans (he.symm.le.trans ((le_abs_self _).trans hb))

#print axioms retainedBound

end EHReflect.Resolution.Mirror
