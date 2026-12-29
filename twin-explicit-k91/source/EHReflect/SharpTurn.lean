import EHReflect.SharpSecond

/-! Differentiate the transition times its affine prefactor at the unscaled location. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four

theorem turn_d (x : ℝ) :
    HasDerivAt turn (Real.smoothTransition (x-1/2)+x*deriv Real.smoothTransition (x-1/2)) x := by
  have ht := ((transition 1).next.1 (x-1/2)).comp x ((hasDerivAt_id' x).sub_const (1/2:ℝ))
  simpa only [Function.comp_def,one_mul,mul_one,turn] using (hasDerivAt_id' x).mul ht

theorem turn_dd (x : ℝ) :
    HasDerivAt (deriv turn)
      (2*deriv Real.smoothTransition (x-1/2)+x*deriv (deriv Real.smoothTransition) (x-1/2)) x := by
  have hi := (hasDerivAt_id' x).sub_const (1/2:ℝ)
  have h := (transition 2).next
  have ht := (h.1 (x-1/2)).comp x hi
  have hu := (h.2.next.1 (x-1/2)).comp x hi
  rw [show deriv turn = (fun x => Real.smoothTransition (x-1/2)+
      x*deriv Real.smoothTransition (x-1/2)) from funext fun t => (turn_d t).deriv]
  have hv := ht.add ((hasDerivAt_id' x).mul hu)
  simp only [Function.comp_def,one_mul,mul_one] at hv
  convert hv using 1
  ring

theorem turn_bounds (x : ℝ) : |deriv turn x| ≤ 4 ∧ |deriv (deriv turn) x| ≤ 126 := by
  rcases le_or_gt 0 x with hx|hx
  · rcases le_or_gt x (3/2) with hy|hy
    · have hx' : |x| ≤ 3/2 := by rwa [abs_of_nonneg hx]
      rw [(turn_d x).deriv,(turn_dd x).deriv]
      constructor
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (add_le_add (Real.smoothTransition.le_one _)
          (mul_le_mul hx' (slope _) (abs_nonneg _) (by norm_num))).trans (by norm_num)
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
        exact (add_le_add (mul_le_mul_of_nonneg_left (slope _) (by norm_num : (0:ℝ) ≤ 2))
          (mul_le_mul hx' (second_bound _) (abs_nonneg _) (by norm_num))).trans (by norm_num)
    have hh : turn =ᶠ[𝓝 x] (fun t => t) :=
      (lt_mem_nhds hy).mono fun t ht => turn_linear ht.le
    have hh' : deriv turn =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
      filter_upwards [lt_mem_nhds hy] with y hy'
      have he : turn =ᶠ[𝓝 y] (fun t => t) :=
        (lt_mem_nhds hy').mono fun t ht => turn_linear ht.le
      rw [he.deriv_eq,(hasDerivAt_id' _).deriv]
    rw [hh.deriv_eq,(hasDerivAt_id' _).deriv,hh'.deriv_eq,deriv_const]
    norm_num
  have h₀ (y : ℝ) (hy : y < 0) : turn y = 0 := turn_zero (by linarith)
  rw [zero_deriv_head h₀ x hx,zero_deriv_head (zero_deriv_head h₀) x hx]
  norm_num

#print axioms turn_d
#print axioms turn_dd
#print axioms turn_bounds
end EHReflect.Resolution.Sharp
