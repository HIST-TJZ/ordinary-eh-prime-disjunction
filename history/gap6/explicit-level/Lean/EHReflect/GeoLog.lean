import EHReflect.GeoAtom

/-! The integral of one truncated inverse is logarithmic. No estimate on a multivariate correlation enters here. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {M : ℕ} {u : ℝ}

theorem geomOne (M : ℕ) : OneTest (geom M) := by
  refine ⟨(geomCont M).measurable,M,Nat.cast_nonneg _,?_⟩
  intro x hx
  obtain ⟨hn,hu,_⟩ := geomBounds M hx
  exact (abs_of_nonneg hn).le.trans hu

theorem stripConst (hu : 0 < u) (hs : u < 1) (C : ℝ) :
    (∫ x, (Ioc 0 u).indicator (fun _ => C) x ∂unitMeasure) = u*C := by
  have ht : Ioc 0 u ∩ Ioo 0 1 = Ioc (0:ℝ) u := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h,h.1,h.2.trans_lt hs⟩⟩
  rw [integral_indicator measurableSet_Ioc,unitMeasure,
    Measure.restrict_restrict measurableSet_Ioc,ht,setIntegral_const,
    Real.volume_real_Ioc,sub_zero,max_eq_left hu.le,smul_eq_mul]

theorem logCost (hm : 2 ≤ M) :
    (∫ x, geom M x ∂unitMeasure) ≤ 1 + Real.log (M:ℝ) := by
  let u := 1/(M:ℝ)
  have hm' : (1:ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hp : 0 < (M:ℝ) := zero_lt_one.trans hm'
  have hu : 0 < u := by unfold u;positivity
  have hs : u < 1 := (div_lt_one hp).mpr hm'
  let f := (Ioc 0 u).indicator (fun _ => (M:ℝ))
  have hf : Integrable f unitMeasure := (integrable_const _).indicator measurableSet_Ioc
  have hg := (densityAtom_test hu).integrable
  refine (integral_mono_ae (geomOne M).integrable (hf.add hg) ?_).trans_eq ?_
  · unfold unitMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change geom M x ≤ f x + densityAtom u x
    obtain ⟨_,h₁,h₂⟩ := geomBounds M ⟨hx.1.le,hx.2.le⟩
    by_cases hx' : u < x
    · rw [densityAtom,sieveGate,if_pos hx']
      exact ((le_div_iff₀' hx.1).mpr h₂).trans (le_add_of_nonneg_left
        (indicator_nonneg (fun _ _ => Nat.cast_nonneg _) x))
    · have he : x ∈ Ioc 0 u := ⟨hx.1,not_lt.mp hx'⟩
      unfold f
      rw [indicator_of_mem he,densityAtom,sieveGate,if_neg hx',add_zero]
      exact h₁
  · simp only [Pi.add_apply]
    rw [integral_add hf hg,densityAtom_int hu hs.le]
    unfold f
    rw [stripConst hu hs]
    simp only [u,one_div,inv_inv,inv_mul_cancel₀ hp.ne']

theorem geomNonneg (M : ℕ) : 0 ≤ ∫ x, geom M x ∂unitMeasure := by
  apply integral_nonneg_of_ae
  unfold unitMeasure
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (geomBounds M ⟨hx.1.le,hx.2.le⟩).1

theorem tensorCube (M n : ℕ) : (∫ t, tensor M t ∂cube n) = (∫ x, geom M x ∂unitMeasure)^n := by
  induction n with
  | zero => simp [cube,tensor]
  | succ n ih =>
    rw [(continuous_STest (tensorCont M) (n+1)).cube_split]
    have he : ∀ x t, tensor M (x::t) = geom M x*tensor M t := fun x t => by simp [tensor]
    simp_rw [he,integral_const_mul,ih]
    rw [integral_mul_const,pow_succ']

#print axioms stripConst
#print axioms logCost
#print axioms tensorCube

end EHReflect.Resolution.Geo
