import EHReflect.Vague
import Mathlib.Topology.UrysohnsLemma

/-! Transfer continuous upper estimates to all measurable projected tests
on an open patch, with no continuity requirement on the patch boundary. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set CompactlySupported

variable {ι X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace X] [BorelSpace X] in
theorem bump {K U : Set X} (hk : IsCompact K) (ho : IsOpen U) (h : K ⊆ U) :
    ∃ f : C_c(X,ℝ), (∀ x ∈ K, f x = 1) ∧ (∀ x ∉ U, f x = 0) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) := by
  obtain ⟨f,h₁,h₀,hc,hr⟩ := exists_continuous_one_zero_of_isCompact hk ho.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr h)
  exact ⟨⟨f,hc⟩,fun _ hx => h₁ hx,fun _ hx => h₀ hx,hr⟩

variable {μ : Measure X} [μ.Regular] {ν : Measure Y} [ν.OuterRegular]

theorem projection_le {a : X → Y} (ha : Continuous a) {D : Set X} (hd : IsOpen D)
    (h : ∀ (f : C_c(Y,ℝ)) (g : C_c(X,ℝ)), (∀ y, 0 ≤ f y) → (∀ x, 0 ≤ g x) →
      (∀ x, g x ≤ f (a x)) → (∀ x ∉ D, g x = 0) →
      (∫ x, g x ∂μ) ≤ ∫ y, f y ∂ν) :
    (μ.restrict D).map a ≤ ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply ha.measurable hs,Measure.restrict_apply (ha.measurable hs),
    s.measure_eq_iInf_isOpen ν]
  simp only [le_iInf_iff]
  intro U hU ho
  have ht := (ho.preimage ha).inter hd
  apply le_trans (measure_mono (inter_subset_inter_left D (preimage_mono hU)))
  rw [ht.measure_eq_iSup_isCompact μ]
  simp only [iSup_le_iff]
  intro K hk hc
  obtain ⟨f,hf₁,hf₀,hf⟩ := bump (hc.image ha) ho
    (image_subset_iff.mpr (hk.trans inter_subset_left))
  obtain ⟨g,hg₁,hg₀,hg⟩ := bump hc ht hk
  let k : C_c(X,ℝ) := ⟨⟨fun x => g x * f (a x),
    (map_continuous g).mul ((map_continuous f).comp ha)⟩,g.hasCompactSupport.mul_right⟩
  have hk₁ (x : X) (hx : x ∈ K) : k x = 1 := by
    change g x * f (a x) = _
    rw [hg₁ _ hx,hf₁ _ (mem_image_of_mem a hx),one_mul]
  have hk₀ (x : X) (hx : x ∉ D) : k x = 0 := by
    change g x * f (a x) = _
    rw [hg₀ _ (fun hx' => hx hx'.2),zero_mul]
  have hkpos (x : X) : 0 ≤ k x := mul_nonneg (hg x).1 (hf _).1
  have hle (x : X) : k x ≤ f (a x) := mul_le_of_le_one_left (hf _).1 (hg x).2
  exact ((k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport).measure_le_integral
    (Eventually.of_forall hkpos) (fun x hx => (hk₁ x hx).ge)).trans
    ((ENNReal.ofReal_le_ofReal (h f k (fun y => (hf y).1) hkpos hle hk₀)).trans
      (integral_le_measure (fun y _ => (hf y).2) (fun y hy => (hf₀ y hy).le)))

theorem no_mass {U : Set X} (ho : IsOpen U)
    (h : ∀ f : C_c(X,ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∀ x ∉ U, f x = 0) → (∫ x, f x ∂μ) ≤ 0) : μ U = 0 := by
  rw [ho.measure_eq_iSup_isCompact μ]
  apply le_zero_iff.mp
  simp only [iSup_le_iff]
  intro K hk hc
  obtain ⟨f,hf₁,hf₀,hf⟩ := bump hc ho hk
  apply le_trans ((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).measure_le_integral
    (Eventually.of_forall fun x => (hf x).1) (fun x hx => (hf₁ x hx).ge))
  exact ENNReal.ofReal_eq_zero.mpr (h f hf hf₀) |>.le

#print axioms projection_le
#print axioms no_mass
end EHReflect.Limit
