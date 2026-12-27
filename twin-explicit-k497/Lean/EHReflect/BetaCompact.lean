import EHReflect.BetaBands

/-! On the retained odd ranks, the only surviving term is the single centered residual times the opposite singleton. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Mirror

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {ρ : ℝ} {k n : ℕ}

theorem upper (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hret : ∀ᶠ i in (u : Filter ℕ), Holds (R i) (Retain ρ))
    (hp : ∀ᶠ i in (u : Filter ℕ), (R i).Pos)
    (hn : ∀ᶠ i in (u : Filter ℕ), Holds (R i) noAtoms)
    (h₁ : unitRows u R first) (h₂ : unitRows u R last)
    (ha : OpenRows u R first last cap) (hc : OpenRows u R last first cap)
    (j : ℕ) (hk : k=4*n)
    {L : ℝ} (hL : ∀ᶠ i in (u : Filter ℕ), L ≤ (R i).eval (blend j k)) :
    L ≤ due k := by
  obtain ⟨μ,hμ,hv⟩ := ha.limit hp
  haveI : μ.Regular := hμ
  have hs := hv.fixed hp (List.continuous_sum.comp fst_cont) h₁
  have hs' := hv.fixed hp (List.continuous_sum.comp snd_cont) h₂
  have hp₂ := hc.projection hp hv snd_cont fst_cont capNN
    ((hs.and hs').mono fun w hw => ⟨⟨w.2.2,hw.2⟩,⟨w.1.2,hw.1⟩⟩)
  have hodd : ∀ᵐ w ∂μ, (first w).sum = 1 ∧ Odd (first w).length ∧
                       (last w).sum = 1 ∧ Odd (last w).length := by
    filter_upwards [hs,hs',hv.closed hp (retains_closed ρ) hret] with w h h' ho
    exact ⟨h,ho.2.1,h',ho.2.2⟩
  have ht := retained_tight hρ hρ' hret hp h₁ h₂
  have hi {g : Pair → ℝ} (hg : Continuous g) : Integrable g μ :=
    integrable_of_rows hg hp hv ((ht g).bounded hg hp hv)
  have hc' : Continuous (bump k) :=
    (Weighted.rightRegular k).smooth.continuous.sub (Weighted.leftRegular k).smooth.continuous
  have hi' := hi (((Q_cont hc').comp snd_cont).mul (single_cont.comp fst_cont))
  have hb := bands hk snd_cont.measurable fst_cont.measurable hp₂ hs hi'
  have hn' := hv.closed hp noAtoms_closed hn
  have hpair : (∫ w, Q (bump k) (last w) * Four.single (first w) ∂μ) =
      ∫ w, blend j k w ∂μ := by
    apply integral_congr_ae
    filter_upwards [hodd,hn'] with w hw hno
    rw [blend,symOdd _ _ hw.1 hw.2.1,bumpQ _ hw.2.2.1 hw.2.2.2,mul_comm]
    by_cases hs : (first w).length = 1
    · have hne : (last w).length ≠ 1 := fun hh => hno ⟨hs,hh⟩
      simp [Four.single,rankOne,hne]
    · simp [Four.single,rankOne,hs]
  have hb' := (norm_integral_le_integral_norm
    (fun w => Q (bump k) (last w) * Four.single (first w)) (μ:=μ)).trans hb
  rw [hpair,Real.norm_eq_abs] at hb'
  have htk := ht (blend j k)
  obtain ⟨C,hC⟩ := htk.bounded (blendCont j k) hp hv
  have hl := bounded_real (f := fun i => (R i).eval (blend j k)) (u := u)
    ⟨C,(hp.and hC).mono fun i h => (Row.abs_le h.1 (fun _ _ => le_refl _)).trans h.2⟩
  have he := htk.transfer (blendCont j k) hp hv hl
  exact (ge_of_tendsto hl hL).trans (he.symm.le.trans ((le_abs_self _).trans hb'))


#print axioms upper

end EHReflect.Resolution.Beta
