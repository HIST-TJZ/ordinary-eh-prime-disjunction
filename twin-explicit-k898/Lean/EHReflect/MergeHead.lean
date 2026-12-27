import EHReflect.SplitBase

/-! Lebesgue disintegration by a split coordinate, including the end ranks. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter

def orderedSlice (n : ℕ) (s : ℝ) (f : Parts → ℝ) (x y : ℝ) :=
  sliceTwo n s f x (max 0 (y-x))

namespace STest
variable {f : Parts → ℝ} {n i : ℕ} {s : ℝ}

theorem ordered_box (hf : STest (n+3) f) (hs' : s ≤ 1) :
    BoxIntegrable s (orderedSlice n s f) := by
  obtain ⟨B,hB,h⟩ := hf.bd
  have hm : Measurable (Function.uncurry (orderedSlice n s f)) :=
    (sliceTwo_meas n s hf.meas).comp
      (measurable_fst.prodMk (measurable_const.max (measurable_snd.sub measurable_fst)))
  unfold BoxIntegrable boxMeasure
  apply (integrable_const B).mono' hm.aestronglyMeasurable
  have hx : ∀ᵐ p ∂(volume.restrict (Icc 0 s)).prod (volume.restrict (Icc 0 s)), p.1 ∈ Icc 0 s :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hy : ∀ᵐ p ∂(volume.restrict (Icc 0 s)).prod (volume.restrict (Icc 0 s)), p.2 ∈ Icc 0 s :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hx,hy] with p hp hq
  unfold Function.uncurry orderedSlice sliceTwo
  have ht : max 0 (p.2-p.1) ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (by linarith [hq.2,hp.1])⟩
  apply int_bound hB _ (by linarith [hp.1,ht.1] : s-p.1-max 0 (p.2-p.1) ≤ 1)
  intro l hl hb
  exact h _ (by simp [hl]) ((hb.cons ht).cons ⟨hp.1,hp.2.trans hs'⟩)

theorem branch_residual (hf : STest (n+3) f) (hs' : s ≤ 1) {y : ℝ}
    (hy : y ∈ Icc (0:ℝ) s) :
    residual n s (branch 0 f) y = ∫ x in (0:ℝ)..y, orderedSlice n s f x y := by
  let g := fun (l : Parts) (x : ℝ) => f (x::(y-x)::l)
  have h₀ : Measurable (Function.uncurry g) :=
    hf.meas.comp (mcons measurable_snd (mcons (measurable_const.sub measurable_snd) measurable_fst))
  have hi : Integrable (Function.uncurry g)
      ((simplex n (s-y)).prod (volume.restrict (Icc 0 y))) := by
    obtain ⟨A,_,ha⟩ := hf.bd
    apply (integrable_const A).mono' h₀.aestronglyMeasurable
    have hl : ∀ᵐ p ∂(simplex n (s-y)).prod (volume.restrict (Icc 0 y)),
        p.1.length = n+1 ∧ inBox p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (simplex_box n (by linarith [hy.1]))
    have hx : ∀ᵐ p ∂(simplex n (s-y)).prod (volume.restrict (Icc 0 y)), p.2 ∈ Icc 0 y :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hl,hx] with p hp hq
    rw [Real.norm_eq_abs]
    exact ha _ (by simp [hp.1]) ((hp.2.cons ⟨sub_nonneg.mpr hq.2,by linarith [hq.1,hy.2]⟩).cons
      ⟨hq.1,hq.2.trans (hy.2.trans hs')⟩)
  simp only [residual,branch_zero]
  simp_rw [← int_Icc hy.1]
  rw [integral_integral_swap (f:=g) hi]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  simp only [g,orderedSlice,sliceTwo,max_eq_right (sub_nonneg.mpr hx.2),
    show s-x-(y-x)=s-y by ring]

theorem branch_first (hf : STest (n+2) f) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∫ l, branch 0 f l ∂simplex n s) = ∫ l, f l ∂simplex (n+1) s := by
  cases n with
  | zero =>
    rcases hs.eq_or_lt with he|he
    · simp [simplex_void _ he.ge]
    rw [simplex_atom he,integral_dirac,branch_zero,hf.rank_two hs hs']
  | succ n =>
    rw [(hf.branch_test (i:=0) (by omega)).split hs hs',hf.two_split hs hs']
    calc
      _ = ∫ y in (0:ℝ)..s, ∫ x in (0:ℝ)..y, orderedSlice n s f x y := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hs] at hy
        exact hf.branch_residual hs' hy
      _ = ∫ x in (0:ℝ)..s, ∫ y in x..s, orderedSlice n s f x y :=
        (tri_order hs (hf.ordered_box hs')).2.2.symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hs] at hx
        have he := intervalIntegral.integral_comp_sub_right (a:=x) (b:=s) (sliceTwo n s f x) x
        rw [sub_self] at he
        dsimp only
        rw [← he]
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hx.2] at hy
        exact congrArg (sliceTwo n s f x) (max_eq_right (sub_nonneg.mpr hy.1))

theorem branch_eq (hf : STest (n+2) f) (hi : i ≤ n) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∫ l, branch i f l ∂simplex n s) = ∫ l, f l ∂simplex (n+1) s := by
  induction i generalizing n s f with
  | zero => exact hf.branch_first hs hs'
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [(hf.branch_test (show i+1 < n+2 by omega)).split hs hs',hf.split hs hs']
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hs] at hx
      simp only [residual,branch_cons]
      exact ih (hf.cons ⟨hx.1,hx.2.trans hs'⟩) (by omega) (sub_nonneg.mpr hx.2) (by linarith [hx.1])

#print axioms branch_eq
end STest
end EHReflect
