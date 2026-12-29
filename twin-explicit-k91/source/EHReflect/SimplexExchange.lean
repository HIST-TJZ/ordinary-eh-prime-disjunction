import EHReflect.SimplexTest

/-! Exchange the first two coordinates of any rank, including rank two where
one coordinate is the dependent one. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter

def sliceTwo (n : ℕ) (s : ℝ) (f : Parts → ℝ) (x y : ℝ) :=
  ∫ l, f (x::y::l) ∂simplex n (s-x-y)

theorem sliceTwo_meas (n : ℕ) (s : ℝ) {f : Parts → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (sliceTwo n s f)) := by
  apply simplex_meas (s:=fun p : ℝ × ℝ => s-p.1-p.2)
    (f:=fun p l => f (p.1::p.2::l))
  · exact (measurable_const.sub measurable_fst).sub measurable_snd
  exact hf.comp (mcons measurable_fst.fst (mcons measurable_fst.snd measurable_snd))

namespace STest
variable {n : ℕ} {s : ℝ} {f g : Parts → ℝ}

theorem rank_two (hf : STest 2 f) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∫ l, f l ∂simplex 1 s) = ∫ x in (0:ℝ)..s, f [x,s-x] := by
  rw [hf.split hs hs',← int_Ioo hs,← int_Ioo hs]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  rw [residual,simplex_atom (sub_pos.mpr hx.2),integral_dirac]

theorem two_boxes (hf : STest (n+3) f) (hs' : s ≤ 1) :
    BoxIntegrable s (sliceTwo n s f) := by
  obtain ⟨B,hB,h⟩ := hf.bd
  unfold BoxIntegrable boxMeasure
  apply (integrable_const B).mono' (sliceTwo_meas n s hf.meas).aestronglyMeasurable
  have hx : ∀ᵐ p ∂(volume.restrict (Icc 0 s)).prod (volume.restrict (Icc 0 s)), p.1 ∈ Icc 0 s :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hy : ∀ᵐ p ∂(volume.restrict (Icc 0 s)).prod (volume.restrict (Icc 0 s)), p.2 ∈ Icc 0 s :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hx,hy] with p hp hq
  unfold Function.uncurry sliceTwo
  apply int_bound hB _ (by linarith [hp.1,hq.1] : s-p.1-p.2 ≤ 1)
  intro l hl hb
  exact h _ (by simp [hl])
    ((hb.cons ⟨hq.1,hq.2.trans hs'⟩).cons ⟨hp.1,hp.2.trans hs'⟩)

theorem two_split (hf : STest (n+3) f) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∫ l, f l ∂simplex (n+2) s) =
    ∫ x in (0:ℝ)..s, ∫ y in (0:ℝ)..s-x, sliceTwo n s f x y := by
  rw [hf.split hs hs']
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hs] at hx
  exact (hf.cons ⟨hx.1,hx.2.trans hs'⟩).split (sub_nonneg.mpr hx.2) (by linarith [hx.1])

theorem exchange (hf : STest (n+2) f) (hg : STest (n+2) g)
    (he : ∀ x y l, f (x::y::l) = g (y::x::l)) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∫ l, f l ∂simplex (n+1) s) = ∫ l, g l ∂simplex (n+1) s := by
  cases n with
  | zero =>
    rw [hf.rank_two hs hs',hg.rank_two hs hs']
    have h := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=s)
      (fun x => g [x,s-x]) s
    simp only [sub_self,sub_zero,sub_sub_cancel] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x _
    exact he _ _ _
  | succ n =>
    rw [hf.two_split hs hs',hg.two_split hs hs',(tri_down hs (hf.two_boxes hs')).2.2]
    apply intervalIntegral.integral_congr
    intro x _
    apply intervalIntegral.integral_congr
    intro y _
    simp only [sliceTwo,he,show s-y-x = s-x-y by ring]

end STest

#print axioms STest.exchange
end EHReflect
