import EHReflect.K91OrientedSlab
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments

def coordStep91 (i : ℕ) (x : ℝ) (t : Parts) : ℝ := stepAt x (bring i t)
def coordDown91 (j i : ℕ) (x : ℝ) (t : Parts) : ℝ := stepDown j x (bring i t)

theorem coordDown_cont91 (j i : ℕ) (x : ℝ) : Continuous (coordDown91 j i x) := by
  change Continuous (fun t : Parts => clipStep j (t.getD i 0-x))
  exact (clip_cont j).comp ((parts_coord i).sub continuous_const)

theorem coordStep_ae91 {i : ℕ} (hi : i≤2) (x : ℝ) :
    ∀ᵐ t ∂simplex 2 1, ∀ᶠ j in atTop,coordDown91 j i x t=coordStep91 i x t := by
  have h := ae_bring hi zero_le_one le_rfl (triple_step_limit91 x)
  filter_upwards [h] with t ht
  exact ht.mono fun j hj=>hj.1

def rectTest91 (d r : ℝ) (i : ℕ) (t : Parts) : ℝ :=
  stepAt d t*(1-stepAt (2*d) t)*(1-coordStep91 i r t)

def rectUpper91 (j : ℕ) (d r : ℝ) (i : ℕ) (t : Parts) : ℝ :=
  stepUp j d t*(1-stepDown j (2*d) t)*(1-coordDown91 j i r t)

theorem rectUpper_cont91 (j : ℕ) (d r : ℝ) (i : ℕ) :
    Continuous (rectUpper91 j d r i) :=
  ((up_cont j d).mul (continuous_const.sub (down_cont j (2*d)))).mul
    (continuous_const.sub (coordDown_cont91 j i r))

theorem rectUpper_bounds91 (j : ℕ) (d r : ℝ) (i : ℕ) (t : Parts) :
    0≤rectTest91 d r i t ∧ rectTest91 d r i t≤rectUpper91 j d r i t ∧ rectUpper91 j d r i t≤1 := by
  have ha := step_bounds j d t
  have hb := step_bounds j (2*d) t
  have hc := step_bounds j r (bring i t)
  unfold rectTest91 rectUpper91 coordStep91 coordDown91
  have a0 : 0≤stepAt d t := ha.1.trans ha.2.1
  have b0 : 0≤1-stepAt (2*d) t := sub_nonneg.mpr (hb.2.2.1.trans hb.2.2.2)
  have c0 : 0≤1-stepAt r (bring i t) := sub_nonneg.mpr (hc.2.2.1.trans hc.2.2.2)
  have a1 := ha.2.2.1
  have b1 := sub_le_sub_left hb.2.1 1
  have c1 := sub_le_sub_left hc.2.1 1
  have au := a0.trans a1
  have bu := b0.trans b1
  have cu := c0.trans c1
  refine ⟨by positivity,?_,?_⟩
  · exact mul_le_mul (mul_le_mul a1 b1 b0 au) c1 c0 (mul_nonneg au bu)
  · exact (mul_le_mul (mul_le_mul ha.2.2.2 (sub_le_self _ hb.1) bu zero_le_one) (sub_le_self _ hc.1) cu (by norm_num)).trans (by norm_num)

theorem rectUpper_ae91 {i : ℕ} (hi : i≤2) (d r : ℝ) :
    ∀ᵐ t ∂simplex 2 1, ∀ᶠ j in atTop,rectUpper91 j d r i t=rectTest91 d r i t := by
  filter_upwards [triple_step_limit91 d,triple_step_limit91 (2*d),coordStep_ae91 hi r] with t h1 h2 h3
  filter_upwards [h1,h2,h3] with j h1j h2j h3j
  simp only [rectUpper91,rectTest91,h1j.2,h2j.1,h3j]

theorem rectUpper_dual91 {a : Parts→ℝ} (ha : STest 3 a) {i : ℕ} (hi : i≤2) (d r : ℝ) :
    Tendsto (fun j=>dual 2 a (rectUpper91 j d r i)) atTop (𝓝 (dual 2 a (rectTest91 d r i))) := by
  apply tendsto_integral_of_dominated_convergence (fun t=>|a t|)
  · intro j
    exact (ha.meas.mul (rectUpper_cont91 j d r i).measurable).aestronglyMeasurable
  · exact (ha.integrable le_rfl).abs
  · intro j
    refine Eventually.of_forall fun t => ?_
    have h := rectUpper_bounds91 j d r i t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.1.trans h.2.1)]
    exact mul_le_of_le_one_right (abs_nonneg _) h.2.2
  · filter_upwards [rectUpper_ae91 hi d r] with t ht
    exact tendsto_const_nhds.congr' (ht.mono fun j hj=>by simp only [hj])

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Parts}
theorem rect_eventual_upper91 {a : Parts→ℝ} (h : Realizes u R 2 a) (ha : STest 3 a)
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    {i : ℕ} (hi : i≤2) (d r : ℝ) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n in (u:Filter ι),(R n).eval (rectTest91 d r i)≤dual 2 a (rectTest91 d r i)+ε := by
  have hl := rectUpper_dual91 ha hi d r
  obtain ⟨j,hj⟩ := (hl.eventually (gt_mem_nhds (show dual 2 a (rectTest91 d r i) <
    dual 2 a (rectTest91 d r i)+ε by linarith))).exists
  filter_upwards [hp,(h _ (rectUpper_cont91 j d r i)).eventually (gt_mem_nhds hj)] with n hn hh
  exact (Row.mono hn (fun w _=>(rectUpper_bounds91 j d r i ((R n).point w)).2.1)).trans hh.le

#print axioms rectUpper_dual91
#print axioms rect_eventual_upper91
end EHReflect.Limit
