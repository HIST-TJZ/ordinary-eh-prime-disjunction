import EHReflect.WindowBoundary

/-! Order squeeze: discontinuous rank-two edge tests need no assumption
of uniform prime distribution in changing windows. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments

variable {d f : Parts → ℝ}

theorem step_dual (hd : STest 2 d) (hf : Continuous f) (x : ℝ)
    (s : ℕ → Parts → ℝ) (hs : ∀ j, Continuous (s j))
    (hb : ∀ j t, 0 ≤ s j t ∧ s j t ≤ 1)
    (he : ∀ᵐ t ∂simplex 1 1, ∀ᶠ j in atTop, s j t = stepAt x t) :
    Tendsto (fun j => dual 1 d (fun t => f t * s j t)) atTop
      (𝓝 (dual 1 d (fun t => f t * stepAt x t))) := by
  apply tendsto_integral_of_dominated_convergence (fun t => |d t * f t|)
  · exact fun j => (hd.meas.mul (hf.mul (hs j)).measurable).aestronglyMeasurable
  · exact ((hd.mul (continuous_STest hf _)).integrable le_rfl).abs
  · intro j
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs,← mul_assoc,abs_mul,abs_of_nonneg (hb j t).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb j t).2
  · filter_upwards [he] with t ht
    exact tendsto_const_nhds.congr' (ht.mono fun j hj => by simp only [hj])

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Parts}

theorem Realizes.edge (h : Realizes u R 1 d) (hd : STest 2 d)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (hf : Continuous f) (hf₀ : ∀ t, 0 ≤ f t) (x : ℝ) :
    Tendsto (fun i => (R i).eval (fun t => f t * stepAt x t)) u
      (𝓝 (dual 1 d (fun t => f t * stepAt x t))) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have hl := step_dual hd hf x (fun j => stepDown j x) (fun j => down_cont j x)
      (fun j t => ⟨(step_bounds j x t).1,(step_bounds j x t).2.1.trans
        ((step_bounds j x t).2.2.1.trans (step_bounds j x t).2.2.2)⟩)
      ((step_limit x).mono fun _ ht => ht.mono fun _ hh => hh.1)
    obtain ⟨j,hj⟩ := (hl.eventually (lt_mem_nhds hy)).exists
    filter_upwards [hp,(h _ (hf.mul (down_cont j x))).eventually (lt_mem_nhds hj)] with i hi hh
    exact lt_of_lt_of_le hh (Row.mono hi fun b _ =>
      mul_le_mul_of_nonneg_left (step_bounds j x _).2.1 (hf₀ _))
  · intro y hy
    have hl := step_dual hd hf x (fun j => stepUp j x) (fun j => up_cont j x)
      (fun j t => ⟨(step_bounds j x t).1.trans ((step_bounds j x t).2.1.trans
        (step_bounds j x t).2.2.1),(step_bounds j x t).2.2.2⟩)
      ((step_limit x).mono fun _ ht => ht.mono fun _ hh => hh.2)
    obtain ⟨j,hj⟩ := (hl.eventually (gt_mem_nhds hy)).exists
    filter_upwards [hp,(h _ (hf.mul (up_cont j x))).eventually (gt_mem_nhds hj)] with i hi hh
    exact lt_of_le_of_lt (Row.mono hi fun b _ =>
      mul_le_mul_of_nonneg_left (step_bounds j x _).2.2.1 (hf₀ _)) hh

#print axioms Realizes.edge
end EHReflect.Limit
