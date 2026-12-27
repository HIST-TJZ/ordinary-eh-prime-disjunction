import EHReflect.SupportCube

/-! Use the rescaled cutoff u, so that the original cutoff is f*u. The only large-coordinate cost is 1/f. -/
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

def cost (m : ℕ) (u f s : ℝ) (F : ℝ → ℝ) :=
  rankTotal m (f*u) s (fun _ => 1) (testFour (rescale f F))

def band (m : ℕ) (u v f s : ℝ) (F : ℝ → ℝ) :=
  bandTotal m (f*u) (f*v) s (fun _ => 1) (testFour (rescale f F))

variable {u f s B : ℝ} {F : ℝ → ℝ} {n : ℕ}

theorem scaled (hf : 0 < f) (hg : ProfileTest F) : ProfileTest (rescale f F) := by
  obtain ⟨c,hc,h⟩ := hg.bd
  exact ⟨hg.meas.comp (measurable_id.div_const f),c,hc,
    fun _ hx => h _ (div_nonneg hx hf.le)⟩

theorem exp_price (hu : 0 < u) (hf : 0 < f) :
    Real.exp (price (f*u) f) = (1/f)*(1/u)^18 := by
  rw [price,show 1/(f*u) = 1/f*(1/u) by ring,
    Real.log_mul (by positivity : 1/f ≠ 0) (by positivity : 1/u ≠ 0)]
  rw [show 18*(Real.log (1/f)+Real.log (1/u))-17*Real.log (1/f) =
       Real.log (1/f) + (18:ℕ)*Real.log (1/u) by push_cast;ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity : 0 < 1/f),
    Real.exp_log (by positivity : 0 < 1/u)]

theorem rough (hu : 0 < u) (hu' : u ≤ 1) (hf : 0 < f) (ht : f ≤ 1)
    (hs : 1/8 ≤ s) (hs' : s ≤ 1) (h : SmoothCost n B F) (he : Ends F) (m : ℕ) :
    cost m u f s F ≤ 144*B^4*(1/f)*(1/u)^18 := by
  have hs₀ : 0 < s := by linarith
  have hh := mul_pos hf hu
  have hv := mul_le_of_le_one_right hf.le hu'
  have hp := price_nn hh hv ht
  have ha : s * cost m u f s F ≤ 16*B^4*Real.exp (price (f*u) f) := by
    rw [cost,rankTotal,mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hp m)
      (show 0 ≤ 16*B^4 by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [one_mul,← mul_div_assoc]
    exact Support.rank hh hv ht hs₀.le hs' (scaled hf h.profile)
      (fun _ hx => h.bound _ (div_nonneg hx hf.le))
      (fun _ hx => he _ ((one_le_div hf).mpr hx)) i
  rw [exp_price hu hf] at ha
  apply le_of_mul_le_mul_left _ hs₀
  have hx := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ 144*B^4*(1/f)*(1/u)^18 by positivity)
  have hy : 0 ≤ B^4*(1/f)*(1/u)^18 := by positivity
  linarith only [ha,hx,hy]

theorem start (hu : 1/16 ≤ u) (hu' : u ≤ 1) (hf : 0 < f) (ht : f ≤ 1)
    (hs : 1/8 ≤ s) (hs' : s ≤ 1) (h : SmoothCost n B F) (he : Ends F) (m : ℕ) :
    cost m u f s F ≤ startCost B * (1/f) := by
  have h₀ : 0 < u := by linarith
  have hu₀ : 1/u ≤ 16 := (div_le_iff₀ h₀).mpr (by linarith)
  refine (rough h₀ hu' hf ht hs hs' h he m).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu₀ 18)
    (show 0 ≤ 144*B^4*(1/f) by positivity)).trans_eq (by unfold startCost;ring)

#print axioms exp_price
#print axioms rough
#print axioms start

end EHReflect.Resolution.Support
