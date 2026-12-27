import EHReflect.PreScale
import EHReflect.SquareLimit
import EHReflect.Vague
import EHReflect.SieveSquare

/-! Normalized short kernels, including a common scalar limit along
the same ultrafilter used for both forward and reversed ordered rows. -/
noncomputable section
namespace EHReflect.Short
open Filter Topology Limit

def factor (X : ℕ) := Real.log X / D X (pre X)
def single (X : ℕ) (F : ℝ → ℝ) := factor X * raw (Real.log X) (large X (pre X)) F 0
def paired (X : ℕ) (b : ℝ) (F : ℝ → ℝ) :=
  factor X * squareKernel (b*Real.log X) (large X (pre X)) F

variable {X k : ℕ} {b B : ℝ} {F : ℝ → ℝ}

theorem factor_pos (h : Window X (pre X)) : 0 < factor X := div_pos h.log_pos h.D_pos

theorem single_tendsto (hF : Ends F) (h : SmoothCost (k+6) B F) :
    Tendsto (fun X => single X F) atTop (𝓝 (-deriv F 0)) := by
  have ht : Tendsto (fun X => 70*B*(Real.log (pre X)/Real.log X)) atTop (𝓝 0) := by
    simpa only [mul_zero] using pre_ratio.const_mul (70*B)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [window_eventual,ht.eventually (gt_mem_nhds hε)] with X hw hs
  rw [Real.dist_eq,sub_neg_eq_add]
  rw [← mul_div_assoc] at hs
  exact lt_of_le_of_lt (hw.single_error hF h le_rfl) hs

theorem single_approximant (j : ℕ) :
    Tendsto (fun X => single X (Four.approximant j)) atTop (𝓝 1) := by
  obtain ⟨B,hB⟩ := Four.approximant_cost j 6
  have he : Ends (Four.approximant j) := fun x hx =>
    Four.profile_zero (Four.width_pos _) (by linarith [Four.width_pos j])
  simpa only [(Four.approximant_at_zero j).deriv,neg_neg] using
    single_tendsto (k:=0) he hB

theorem paired_bounds (hw : Window X (pre X)) (hb : 0 < b) (hb' : b ≤ 1)
    (hv : 1 ≤ b*Real.log X) (hl : Real.log (pre X) ≤ 2*(b*Real.log X))
    (hF : Ends F) (h : SmoothCost (k+4) B F) :
    0 ≤ paired X b F ∧ paired X b F ≤ sqConst B/b := by
  have hn := hw.D_pos
  have hl' := hw.log_pos
  have hc : 0 ≤ sqConst B := by unfold sqConst; positivity
  refine ⟨mul_nonneg (factor_pos hw).le (Short.square_nn (prime_large _ _) _ _),?_⟩
  have hs := hw.square_bound hv (mul_le_of_le_one_left hl'.le hb') hl hF h
  have he := hs.trans (mul_le_mul_of_nonneg_left (D_lower hw.le) hc)
  rw [paired,factor,div_mul_eq_mul_div,div_le_div_iff₀ hn hb]
  convert he using 1
  ring

theorem scaled_eventual (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ b*Real.log X ∧ Real.log (pre X) ≤ 2*(b*Real.log X) := by
  filter_upwards [window_eventual,(log_top.const_mul_atTop hb).eventually (eventually_ge_atTop 1),
    pre_ratio.eventually (gt_mem_nhds (show 0 < 2*b by positivity))] with X hw he hl
  exact ⟨he,((div_lt_iff₀ hw.log_pos).mp hl).le.trans (by rw [mul_assoc])⟩

theorem base_ends : Ends baseSieve :=
  fun _ hx => Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)

theorem base_cost (k : ℕ) : ∃ B, SmoothCost k B baseSieve :=
  Four.smooth_cost (b:=1) baseSieve_smooth (fun x hx => base_ends x hx.le) k

variable {ι : Type*} (u : Ultrafilter ι) (S : ι → ℕ)
def common (b : ℝ) := limUnder (u : Filter ι) (fun i => paired (S i) b baseSieve)

theorem common_limit (hS : Tendsto S u atTop) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
      (0 ≤ common u S b ∧ common u S b ≤ A/b) ∧
      Tendsto (fun i => paired (S i) b baseSieve) u (𝓝 (common u S b)) := by
  obtain ⟨B,h⟩ := base_cost 4
  refine ⟨sqConst B,by unfold sqConst; positivity,?_⟩
  intro b hb hb'
  have hh : ∀ᶠ i in (u : Filter ι), 0 ≤ paired (S i) b baseSieve ∧
      paired (S i) b baseSieve ≤ sqConst B / b := by
    filter_upwards [hS.eventually window_eventual,hS.eventually (scaled_eventual hb)] with i hw hv
    exact paired_bounds (k:=0) hw hb hb' hv.1 hv.2 base_ends h
  have he : Tendsto (fun i => paired (S i) b baseSieve) u (𝓝 (common u S b)) :=
    bounded_real ⟨sqConst B/b,hh.mono fun _ h => by rw [abs_of_nonneg h.1]; exact h.2⟩
  exact ⟨⟨ge_of_tendsto he (hh.mono fun _ h => h.1),le_of_tendsto he
    (hh.mono fun _ h => h.2)⟩,he⟩

#print axioms common_limit
#print axioms single_approximant
end EHReflect.Short
