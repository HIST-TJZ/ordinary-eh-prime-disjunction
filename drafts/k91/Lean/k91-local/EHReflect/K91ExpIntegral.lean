import EHReflect.K91ExpRect
import Mathlib.MeasureTheory.Integral.Bochner.Basic
noncomputable section
namespace EHReflect
open Finset MeasureTheory Set Filter Topology Moments
open Moments.Coupled Grid Arithmetic

def rect91 (L : ℝ) (M r : ℕ) (l : Parts) :=
  ∑ w ∈ words (range M) r, coeffWord91 L w l

def roughRect91 (L u : ℝ) (M r : ℕ) (f : Parts → ℝ) : Parts → ℝ :=
  (small u)ᶜ.indicator (fun l => Real.exp (-2*L)*rect91 L M r l*f l)

theorem coeffWord_test91 (L : ℝ) (w : Word) :
    STest w.length (coeffWord91 L w) := by
  unfold coeffWord91
  have H := (STest.const w.length (partitionWeight91 w*(2*L)^w.sum)).mul
    (show STest w.length (mon (w.map (fun i=>i-1))) by simpa only [List.length_map] using mon_test (w.map (fun i=>i-1)))
  exact H

theorem rect_test91 (L : ℝ) (M r : ℕ) : STest r (rect91 L M r) := by
  unfold rect91
  have aux (s : Finset Word) (h : ∀ w∈s,w.length=r) :
      STest r (fun l => ∑ w∈s,coeffWord91 L w l) := by
    induction s using Finset.induction_on with
    | empty => simpa using STest.const r 0
    | insert w s hw ih =>
      simp only [sum_insert hw]
      apply STest.add
      · rw [← h w (mem_insert_self _ _)]
        exact coeffWord_test91 _ _
      · exact ih (fun w hw=>h w (mem_insert_of_mem hw))
  exact aux _ (fun w hw=>(words_mem.mp hw).1)

theorem roughRect_test91 (L u : ℝ) (M r : ℕ) {f : Parts → ℝ} (hf : STest r f) :
    STest r (roughRect91 L u M r f) :=
  (((STest.const r (Real.exp (-2*L))).mul (rect_test91 _ _ _)).mul hf).indicator (small_meas u).compl

theorem partialUpperAtom91 {L : ℝ} (hL : 0≤L) (M : ℕ) (l : Parts)
    (hl : ∀ x∈l,0<x) :
    0≤partial91 L M l ∧ partial91 L M l ≤ (l.map (atom91 L)).prod := by
  induction l with
  | nil => simp [partial91]
  | cons x l ih =>
    have hx := hl x (by simp)
    have hr := ih (fun y hy=>hl y (by simp [hy]))
    have hs : 0≤∑ i ∈ range M,seriesCoeff91 L x i := sum_nonneg (fun i _ => coeff91_nn hL hx.le i)
    have htop := (atomSeries91 L x hx).summable.sum_le_tsum (range M)
      (fun i _=>coeff91_nn hL hx.le i)
    rw [(atomSeries91 L x hx).tsum_eq] at htop
    simp only [partial91,List.map_cons,List.prod_cons]
    exact ⟨mul_nonneg hs hr.1,mul_le_mul htop hr.2 hr.1 (hs.trans htop)⟩

theorem expProfile91 {L : ℝ} (hL : 0≤L) : ProfileTest (exp91 L) := by
  refine ⟨by unfold exp91; fun_prop,1,by norm_num,?_⟩
  intro x hx
  unfold exp91
  rw [abs_of_pos (Real.exp_pos _),← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hL hx])

theorem roughRect_limit91 {L u : ℝ} (hL : 0≤L) (hu : 0<u)
    {f : Parts → ℝ} (hf : AllTests f) (hnn : ∀ l,0≤f l) (n : ℕ) :
    Tendsto (fun M : ℕ=>∫ l, roughRect91 L u M (n+1) f l ∂simplex n 1) atTop
      (𝓝 (∫ l,density u l * rankSq (exp91 L) l * f l ∂simplex n 1)) := by
  have ht := (((density_test hu (n+1)).mul (rankSq_test (expProfile91 hL) (n+1))).mul (hf (n+1)))
  apply tendsto_integral_of_dominated_convergence
      (fun l=>density u l * rankSq (exp91 L) l * f l)
      (fun M => (roughRect_test91 L u M (n+1) (hf _)).meas.aestronglyMeasurable)
      (ht.integrable le_rfl)
  · intro M
    filter_upwards [simplex_ae n 1] with l hl
    by_cases h : l∈small u
    · simp [roughRect91,indicator_of_not_mem (show l∉(small u)ᶜ by simpa),density_exclude h]
    · have hcut : ∀ x∈l,u<x := by intro x hx; by_contra hh; exact h ⟨x,hx,by linarith⟩
      have hp := partialUpperAtom91 hL M l (fun x hx=>(hu.trans (hcut x hx)))
      have he : rect91 L M (n+1) l=partial91 L M l := by rw [← hl.1]; exact (partialRect91 _ _ _).symm
      have hmem : l∈(small u)ᶜ := h
      rw [roughRect91,indicator_of_mem hmem,he,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hp.1) (hnn _)),
        expDensity91 hu L l hcut hl.2.2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.2 (Real.exp_pos _).le) (hnn _)
  · filter_upwards [simplex_ae n 1] with l hl
    by_cases h : l∈small u
    · simp [roughRect91,indicator_of_not_mem (show l∉(small u)ᶜ by simpa),density_exclude h,tendsto_const_nhds]
    · have hcut : ∀ x∈l,u<x := by intro x hx; by_contra hh; exact h ⟨x,hx,by linarith⟩
      have he (M : ℕ) : rect91 L M (n+1) l=partial91 L M l := by rw [← hl.1]; exact (partialRect91 _ _ _).symm
      have hmem : l∈(small u)ᶜ := h
      simp only [roughRect91,indicator_of_mem hmem,he,expDensity91 hu L l hcut hl.2.2]
      exact (tendsto_const_nhds.mul (partialLimit91 L l (fun x hx=>hu.trans (hcut x hx)))).mul tendsto_const_nhds

#print axioms roughRect_limit91
end EHReflect
