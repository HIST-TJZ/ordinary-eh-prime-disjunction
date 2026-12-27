import EHReflect.FifthDyadic

/-! Only the zeroth opposite band contributes to a singleton supported on lists of unit sum. -/
noncomputable section
namespace EHReflect.Resolution.Fifth
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

theorem singleton_zero {l : Parts} (hs : l.sum = 1) (h : Four.single l ≠ 0) :
    l ∈ patch 0 := by
  have hl : l.length = 1 := by
    by_contra hh
    exact h (by simp [Four.single,rankOne,hh])
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
  simp only [List.sum_singleton] at hs
  subst x
  left
  norm_num [strip,small,low,dy]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → Parts} {P M D : ℝ} {n : ℕ} {F g : ℝ → ℝ}

theorem bands (hc : Cost P M D) (hP : 0 ≤ P)
    (hu : Measurable u) (hv : Measurable v) (h : Projection μ u v P)
    (hs : ∀ᵐ w ∂μ, (v w).sum = 1)
    (hb : CenterBump (width n) M F g)
    (hi : Integrable (fun w => Q F (u w) * Four.single (v w)) μ) :
    (∫ w, ‖Q F (u w) * Four.single (v w)‖ ∂μ)
      ≤ D*(1-rho)⁻¹*(rho^4)^n := by
  let E := fun i : ℕ => blocks u v (i,0)
  let f := fun w => ‖Q F (u w) * Four.single (v w)‖
  have hE : ∀ i, MeasurableSet (E i) := fun i => blocks_meas hu hv _
  have hdis : Pairwise fun i j => Disjoint (E i) (E j) :=
    fun _ _ hn => blocks_disjoint u v fun h => hn (congrArg Prod.fst h)
  have hid : IntegrableOn f (⋃ i, E i) μ := hi.norm.integrableOn
  have he := hasSum_integral_iUnion hE hdis hid
  have heq : (∫ w in ⋃ i, E i, f w ∂μ) = ∫ w, f w ∂μ := by
    rw [← integral_indicator (MeasurableSet.iUnion hE)]
    apply integral_congr_ae
    filter_upwards [hs] with w hw
    by_cases hz : Four.single (v w) = 0
    · by_cases hm : w ∈ ⋃ i, E i <;> simp [hm,f,hz]
    obtain ⟨i,hi⟩ := patch_cover (u w)
    have hx : w ∈ ⋃ i, E i := mem_iUnion.mpr ⟨i,hi,singleton_zero hw hz⟩
    exact indicator_of_mem hx f
  have hlarge := (summable_geometric_of_lt_one rho_pos.le rho_lt).mul_left (D*(rho^4)^n)
  have hp : ∀ i, (∫ w in E i, f w ∂μ) ≤ D*(rho^4)^n*rho^i := block hc hP h hb hi
  have hh := he.summable.tsum_le_tsum hp hlarge
  rw [he.tsum_eq,heq,tsum_mul_left,tsum_geometric_of_lt_one rho_pos.le rho_lt] at hh
  exact hh.trans_eq (by ring)

#print axioms singleton_zero
#print axioms bands

end EHReflect.Resolution.Fifth
