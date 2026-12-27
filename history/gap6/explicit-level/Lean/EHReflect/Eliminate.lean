import EHReflect.NaturalOrder
import Mathlib.Data.List.GetD

/-! Integrating out the dependent part of the simplex. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter

theorem mark_last_eq {f : Parts → ℝ} (h : SymmetricTest f)
    {n : ℕ} (hf : STest (n+1) f) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∫ l, mark n f l ∂simplex n s) = ∫ l, mark 0 f l ∂simplex n s := by
  induction n generalizing f s with
  | zero => rfl
  | succ n ih =>
    rw [← h.mark_eq hf hs hs',(hf.mark_test (n+1)).split hs hs',
      (hf.mark_test 1).split hs hs']
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hs] at hx
    have h' := ih (h.cons x) (hf.cons ⟨hx.1,hx.2.trans hs'⟩)
      (sub_nonneg.mpr hx.2) (by linarith [hx.1])
    simpa only [residual,mark,List.getD_cons_succ] using h'

theorem density_append (u : ℝ) (l k : Parts) :
    density u (l++k) = density u l * density u k := by
  simp [density]

def cubeCell (u s : ℝ) (f : Parts → ℝ) (l : Parts) : ℝ :=
  sieveGate u (s-l.sum) (density u l * f (finish s l))

theorem cubeCell_eq {n : ℕ} {u : ℝ} (hu : 0 < u) (s : ℝ) (f : Parts → ℝ)
    {l : Parts} (hl : l.length = n) :
    (before s).indicator
      (fun a => mark n (fun k => density u k * f k) (finish s a)) l = cubeCell u s f l := by
  by_cases hh : l ∈ before s
  · rw [indicator_of_mem hh,cubeCell,mark,finish,List.getD_append_right _ _ _ _ hl.le,
      hl,Nat.sub_self,List.getD_cons_zero,density_append]
    have he : density u [s-l.sum] = densityAtom u (s-l.sum) := by simp [density]
    rw [he]
    unfold densityAtom sieveGate
    split
    · next hv =>
      have h₀ := (hu.trans hv).ne'
      field_simp
    · ring
  · rw [indicator_of_not_mem hh,cubeCell,sieveGate,if_neg]
    intro ha
    apply hh
    exact sub_pos.mp (hu.trans ha)

theorem natInt_cube {n : ℕ} {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : Parts → ℝ} (hf : STest (n+1) f) (hy : SymmetricTest f) :
    s * natInt n u s f = (∫ l, cubeCell u s f l ∂cube n) / (n.factorial:ℝ) := by
  let w := fun l => density u l * f l
  have hw : STest (n+1) w := (density_test hu _).mul hf
  have hn : SymmetricTest w := fun l k he =>
    congrArg₂ (· * ·) (density_symm _ l k he) (hy l k he)
  have he : (∫ l, mark n w l ∂simplex n s) = ∫ l, cubeCell u s f l ∂cube n := by
    rw [simplex_int _ _ (hw.mark_test n).meas]
    apply integral_congr_ae
    filter_upwards [cube_ae n] with l hl
    exact cubeCell_eq hu s f hl.1
  change s * ((∫ l, w l ∂simplex n s) / ((n+1).factorial:ℝ)) = _
  rw [← mul_div_assoc,size_mark hn hw hs hs',← mark_last_eq hn hw hs hs',he,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  ring

theorem cubeCell_meas (u s : ℝ) {f : Parts → ℝ} (hf : Measurable f) :
    Measurable (cubeCell u s f) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub sum_meas))
    ((density_meas u).mul (hf.comp (finish_meas s))) measurable_const

theorem cubeCell_integrable {n : ℕ} {u s : ℝ} (hu : 0 < u) (hs' : s ≤ 1)
    {f : Parts → ℝ} (hf : STest (n+1) f) :
    Integrable (cubeCell u s f) (cube n) := by
  have ht := (((density_test hu _).mul hf).mark_test n)
  have hi : IntegrableOn (fun l => mark n (fun k => density u k * f k) (finish s l))
      (before s) (cube n) :=
    (integrable_map_measure ht.meas.aestronglyMeasurable
      (finish_meas s).aemeasurable).mp (ht.integrable hs')
  apply ((integrable_indicator_iff (before_meas s)).mpr hi).congr
  filter_upwards [cube_ae n] with l hl
  exact cubeCell_eq hu s f hl.1

#print axioms natInt_cube
end EHReflect
