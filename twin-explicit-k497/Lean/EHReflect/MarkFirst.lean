import EHReflect.MarkWeight

/-! A uniform first derivative and a uniform scale times second derivative. -/
noncomputable section
namespace EHReflect.Resolution.Marked
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four SizedLimit

def price : ℝ := 2^60

theorem slope (x : ℝ) : |deriv turn x| ≤ price := by
  rcases le_or_gt 0 x with hx|hx
  · rcases le_or_gt x 2 with he|he
    · have hi : Jet (Icc 0 2) 1 2 (fun x => x) := by
        have h := Jet.affine (c:=0) (Icc 0 2) 1 (by norm_num : |(1:ℝ)| ≤ 2)
          (fun x hx => by rw [one_mul,add_zero,abs_of_nonneg hx.1]; exact hx.2)
        simpa only [one_mul,add_zero] using h
      have ht := (transition 1).affine_global (le_refl 1)
        (by norm_num : |(1:ℝ)| ≤ 1) (-(1/2)) (Icc 0 2)
      have hu := hi.mul ht
      simp only [one_mul,← sub_eq_add_neg] at hu
      exact (hu.next.2.bound x ⟨hx,he⟩).trans (by
        norm_num [price,transitionPrice,productPrice,inversePrice,atomPrice,Nat.factorial])
    have hh : turn =ᶠ[𝓝 x] (fun y => y) :=
      (lt_mem_nhds he).mono fun y hy => turn_linear (by linarith)
    rw [hh.deriv_eq,(hasDerivAt_id' _).deriv]
    norm_num [price]
  rw [zero_deriv_head (G:=turn) (b:=0) (fun y hy => turn_zero (by linarith)) x hx]
  norm_num [price]

theorem first (n : ℕ) : SmoothCost 1 price (approximant n) := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp turn_smooth
  refine ⟨fun _ hx => (approximant_le n hx).trans (by norm_num [price]),
    fun x => -deriv turn (location (Four.width n) x),?_,?_,?_⟩
  · intro x
    have he := ((hd (location (Four.width n) x)).hasDerivAt.comp x
      (loc_deriv (Four.width n) x)).const_mul (Four.width n)
    convert he using 1
    have := Four.width_pos n
    field_simp
    ring
  · exact (hc.continuous.comp (continuous_iff_continuousAt.mpr fun x =>
      (loc_deriv (Four.width n) x).continuousAt)).neg
  · intro x _
    rw [abs_neg]
    exact slope _

theorem scaled_price {r : ℝ} {n : ℕ} (h : r ≤ Four.width n) :
    r*secondPrice n ≤ price := by
  refine (mul_le_mul_of_nonneg_right h (approxTwo n).nn).trans ?_
  rw [Four.width,dy,div_pow,one_pow,secondPrice,pow_add,price]
  have hp : (0:ℝ) < 2^n := by positivity
  field_simp
  norm_num
  rw [div_le_iff₀ (by positivity)]
  linarith only [hp]

#print axioms slope
#print axioms first
#print axioms scaled_price

end EHReflect.Resolution.Marked
