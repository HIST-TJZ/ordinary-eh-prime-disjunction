import EHReflect.VagueDom
import EHReflect.MassRows
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Passing a noncompact, possibly unbounded signed profile through a
positive vague limit by an explicit absolute tail test. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set CompactlySupported TopologicalSpace

variable {ι β X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {u : Ultrafilter ι} {R : ι → Row β X}
    {μ : Measure X} {g : X → ℝ}

def Tight (u : Ultrafilter ι) (R : ι → Row β X) (g : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
    ∀ᶠ i in (u : Filter ι), (R i).eval (Kᶜ.indicator fun x => |g x|) ≤ ε

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem eval_sub (r : Row β X) (f k : X → ℝ) : r.eval (f-k) = r.eval f - r.eval k := by
  simp only [Row.eval, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [BorelSpace X] in
theorem Tight.bounded (ht : Tight u R g) (hg : Continuous g)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos) (hv : Vague u (fun i => (R i).eval) μ) :
    ∃ C, ∀ᶠ i in (u : Filter ι), (R i).eval (fun x => |g x|) ≤ C := by
  obtain ⟨K,hK,he⟩ := ht 1 one_pos
  obtain ⟨f,hf,_,hr⟩ := bump hK isOpen_univ (subset_univ _)
  let k : C_c(X,ℝ) := ⟨⟨fun x => f x * |g x|,f.continuous.mul hg.abs⟩,f.hasCompactSupport.mul_right⟩
  let C := ∫ x, k x ∂μ
  refine ⟨C+1+1,?_⟩
  filter_upwards [hp,he,(hv k).eventually (gt_mem_nhds (lt_add_one C))] with i hi he' hb
  apply le_trans _ (add_le_add (le_of_lt hb) he')
  rw [← Row.add]
  refine Row.mono hi fun b _ => ?_
  generalize (R i).point b = x
  change |g x| ≤ f x * |g x| + Kᶜ.indicator (fun y => |g y|) x
  by_cases hx : x ∈ K
  · simp [hx,hf x hx]
  · rw [indicator_of_mem (show x ∈ Kᶜ from hx)]
    exact le_add_of_nonneg_left (mul_nonneg (hr x).1 (abs_nonneg _))

variable [SigmaCompactSpace X] [μ.Regular]

theorem integrable_of_rows (hg : Continuous g)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (hv : Vague u (fun i => (R i).eval) μ)
    (hb : ∃ C, ∀ᶠ i in (u : Filter ι), (R i).eval (fun x => |g x|) ≤ C) : Integrable g μ := by
  have ha : AECover μ atTop (compactCovering X) := by
    refine ⟨Eventually.of_forall fun x => ?_,fun i => (isCompact_compactCovering X i).measurableSet⟩
    obtain ⟨n,hn⟩ := exists_mem_compactCovering x
    exact (eventually_ge_atTop n).mono fun _ h => compactCovering_subset X h hn
  obtain ⟨C,hC⟩ := hb
  apply ha.integrable_of_integral_norm_bounded C
    (fun i => hg.continuousOn.integrableOn_compact (isCompact_compactCovering X i))
  apply Eventually.of_forall
  intro i
  obtain ⟨f,hf,_,hr⟩ := bump (isCompact_compactCovering X i) isOpen_univ (subset_univ _)
  let k : C_c(X,ℝ) := ⟨⟨fun x => f x * |g x|,f.continuous.mul hg.abs⟩,f.hasCompactSupport.mul_right⟩
  have hk : Integrable k μ := k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport
  have he : ∫ x in compactCovering X i, ‖g x‖ ∂μ = ∫ x in compactCovering X i, k x ∂μ := by
    refine setIntegral_congr_fun (isCompact_compactCovering X i).measurableSet fun x hx => ?_
    change ‖g x‖ = f x * |g x|
    rw [hf x hx,one_mul,Real.norm_eq_abs]
  rw [he]
  apply le_trans (setIntegral_le_integral hk (Eventually.of_forall fun x =>
    mul_nonneg (hr x).1 (abs_nonneg (g x))))
  apply le_of_tendsto (hv k)
  filter_upwards [hp,hC] with j hj hm
  exact le_trans (Row.mono hj fun b _ => mul_le_of_le_one_left (abs_nonneg _) (hr _).2) hm

theorem Tight.transfer (ht : Tight u R g) (hg : Continuous g)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos) (hv : Vague u (fun i => (R i).eval) μ)
    {a : ℝ} (ha : Tendsto (fun i => (R i).eval g) u (𝓝 a)) :
    (∫ x, g x ∂μ) = a := by
  have hi := integrable_of_rows hg hp hv (ht.bounded hg hp hv)
  by_contra hn
  let ε := |a - ∫ x, g x ∂μ| / 2
  have he : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)))
  obtain ⟨K,hK,het⟩ := ht ε he
  choose b hb _ hr using fun n =>
    bump (hK.union (isCompact_compactCovering X n)) isOpen_univ (subset_univ _)
  let F := fun n => (⟨⟨fun x => b n x * g x, (b n).continuous.mul hg⟩,
    (b n).hasCompactSupport.mul_right⟩ : C_c(X,ℝ))
  have hF : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |g x|)
      (fun n => (F n).continuous.aestronglyMeasurable) hi.abs
    · intro n
      refine Eventually.of_forall fun x => ?_
      change ‖b n x * g x‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hr n x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hr n x).2
    · refine Eventually.of_forall fun x => ?_
      obtain ⟨m,hm⟩ := exists_mem_compactCovering x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop m] with n hn
      change g x = b n x * g x
      rw [hb n x (Or.inr (compactCovering_subset X hn hm)),one_mul]
  have hm : |a - ∫ x, g x ∂μ| ≤ ε := by
    apply le_of_tendsto ((tendsto_const_nhds.sub hF).abs)
    apply Eventually.of_forall
    intro n
    apply le_of_tendsto ((ha.sub (hv (F n))).abs)
    filter_upwards [hp,het] with i hp' hi'
    change |(R i).eval g - (R i).eval (F n)| ≤ ε
    rw [← eval_sub]
    apply le_trans _ hi'
    apply Row.abs_le hp'
    intro j _
    generalize (R i).point j = x
    change |g x - b n x * g x| ≤ Kᶜ.indicator (fun y => |g y|) x
    by_cases hx : x ∈ K
    · simp [hb n x (Or.inl hx),hx]
    · rw [indicator_of_mem (show x ∈ Kᶜ from hx),← one_sub_mul,abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (hr n x).2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hr n x).1)
  unfold ε at he hm
  linarith

#print axioms integrable_of_rows
#print axioms Tight.transfer
end EHReflect.Limit
