import EHReflect.DensityCompare
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Bounded measurable representatives, chosen before any rank or
coordinate is fixed. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set CompactlySupported
open scoped ENNReal

variable {μ ν : Measure Parts} {C : ℝ}

theorem rn_bounded [IsFiniteMeasure ν] (hC : 0 ≤ C)
    (h : μ ≤ ENNReal.ofReal C • ν) :
    ∃ d : Parts → ℝ, Measurable d ∧ (∀ l, 0 ≤ d l ∧ d l ≤ C) ∧
      ∀ f : Parts → ℝ, (∫ l, f l ∂μ) = ∫ l, d l * f l ∂ν := by
  let τ := ENNReal.ofReal C • ν
  haveI : IsFiniteMeasure τ := Measure.smul_finite ν ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure μ := isFiniteMeasure_of_le τ h
  let d := fun l => min 1 (μ.rnDeriv τ l).toReal
  have hd : Measurable d := measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal
  refine ⟨fun l => C*d l,measurable_const.mul hd,fun l => ⟨mul_nonneg hC
    (le_min zero_le_one ENNReal.toReal_nonneg),mul_le_of_le_one_right hC (min_le_left _ _)⟩,?_⟩
  intro f
  have he : ∀ᵐ l ∂τ, d l = (μ.rnDeriv τ l).toReal := by
    filter_upwards [Measure.rnDeriv_le_one_of_le (show μ ≤ τ from h)] with l hl
    exact min_eq_right (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hl)
  have ha : μ ≪ τ := Measure.absolutelyContinuous_of_le h
  calc
    (∫ l, f l ∂μ) = ∫ l, (μ.rnDeriv τ l).toReal • f l ∂τ :=
      (integral_rnDeriv_smul ha).symm
    _ = ∫ l, d l * f l ∂τ := integral_congr_ae (he.mono fun l hl => by simp only [hl,smul_eq_mul])
    _ = _ := by
      unfold τ
      rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul,← integral_const_mul]
      simp only [mul_assoc]

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Parts} {n : ℕ}

def Limited (u : Ultrafilter ι) (R : ι → Row β Parts) (n : ℕ) (C : ℝ) : Prop :=
  ∀ f : Parts → ℝ, Continuous f → (∀ l, 0 ≤ f l) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (u : Filter ι),
      (R i).eval f ≤ C * (∫ l, f l ∂simplex n 1) + ε

def Realizes (u : Ultrafilter ι) (R : ι → Row β Parts) (n : ℕ) (d : Parts → ℝ) : Prop :=
  ∀ f : Parts → ℝ, Continuous f →
    Tendsto (fun i => (R i).eval f) u (𝓝 (∫ l, d l * f l ∂simplex n 1))

theorem Limited.density (h : Limited u R n C) (hC : 0 ≤ C)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (hk : ∃ K : Set Parts, IsCompact K ∧ ∀ᶠ i in (u : Filter ι), Holds (R i) (· ∈ K)) :
    ∃ d : Parts → ℝ, Measurable d ∧ (∀ l, 0 ≤ d l ∧ d l ≤ C) ∧ Realizes u R n d := by
  obtain ⟨K,hK,he⟩ := hk
  have hb : ∀ T : Set Parts, IsCompact T → ∃ A, ∀ᶠ i in (u : Filter ι), (R i).mass T ≤ A := by
    intro T _
    have h₁ := h (fun _ => 1) continuous_const (fun _ => zero_le_one) 1 one_pos
    refine ⟨_,(hp.and h₁).mono fun i hi => le_trans ?_ hi.2⟩
    exact Row.mono hi.1 fun _ _ => indicator_le_self' (fun _ _ => zero_le_one) _
  obtain ⟨μ,hμ,hv⟩ := Row.limit u R hp hb
  haveI : μ.Regular := hμ
  have hd : μ ≤ ENNReal.ofReal C • simplex n 1 := by
    haveI : IsFiniteMeasure (ENNReal.ofReal C • simplex n 1) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    apply compact_dom
    intro f hf
    rw [integral_smul_measure, ENNReal.toReal_ofReal hC,smul_eq_mul]
    exact tendsto_upper (hv f) (h f f.continuous hf)
  obtain ⟨d,hm,h₀,hf⟩ := rn_bounded hC hd
  refine ⟨d,hm,h₀,?_⟩
  intro f hc
  obtain ⟨b,hb,_,_⟩ := bump hK isOpen_univ (subset_univ _)
  let k : C_c(Parts,ℝ) := ⟨⟨fun l => b l * f l,b.continuous.mul hc⟩,b.hasCompactSupport.mul_right⟩
  have hh (l : Parts) (hl : l ∈ K) : k l = f l := by
    change b l * f l = f l
    rw [hb l hl,one_mul]
  have h₁ : (∫ l, k l ∂μ) = ∫ l, f l ∂μ :=
    integral_congr_ae ((hv.closed hp hK.isClosed he).mono hh)
  rw [← hf,← h₁]
  apply (hv k).congr'
  filter_upwards [he] with i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hw : (R i).w j = 0
  · rw [hw,zero_mul,zero_mul]
  rw [hh _ (hi j hj hw)]

#print axioms rn_bounded
#print axioms Limited.density
end EHReflect.Limit
