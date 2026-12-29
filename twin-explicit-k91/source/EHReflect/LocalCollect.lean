import EHReflect.LocalRaw

/-! A square estimate charging the uniform slope only once. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short SizedLimit

variable {X w : ℕ} {v B M R : ℝ} {F : ℝ → ℝ}

theorem collect (hw : Window X w) (hv : 1 ≤ v) (hx : v ≤ Real.log X)
    (hl : Real.log w ≤ 2*v) (he : Ends F) (h : SmoothCost 6 B F)
    (hr : -harm v X ∅ (fun t => -|deriv F t|) 0 ≤ R*v) :
    ∑ U ∈ roughTags X w v, 1/(Short.val U:ℝ)*debit v X (large X w) F U ≤
      (R+88)*v := by
  have hv' := zero_lt_one.trans_le hv
  have ht : Ends (fun t => -|deriv F t|) := by
    intro x hx'
    simp only [(he.down (k:=5) h) x hx',abs_zero,neg_zero]
  have hm := Sharp.unroll_le (T:=roughTags X w v) (prime_large X w)
    (fun _ hu => (rough_mem.mp hu).1) hv' hx (fun t => neg_nonpos.mpr (abs_nonneg _)) ht
  simp only [debit,mul_add,sum_add_distrib,add_mul]
  exact add_le_add (hm.trans hr) (Sharp.mass_sum hw hv hx hl)

theorem diagonal_bound (hw : Window X w) (hv : 1 ≤ v) (hx : v ≤ Real.log X)
    (hl : Real.log w ≤ 2*v) (he : Ends F) (h : SmoothCost 6 B F)
    (hd : 0 ≤ M) (hs : ∀ x, 0 ≤ x → |deriv F x| ≤ M) (hb : 66*B ≤ v)
    (hr : -harm v X ∅ (fun t => -|deriv F t|) 0 ≤ R*v) :
    v*squareKernel v (large X w) F ≤ (M+1)*(R+88)*D X w := by
  have hv' := zero_lt_one.trans_le hv
  have hd' : 0 ≤ M+1 := by positivity
  apply le_of_mul_le_mul_left _ hv'
  rw [← mul_assoc,← sq,square_roughTags hv' he]
  have hi := sum_le_sum (s:=roughTags X w v) (fun U hU =>
    diagonal hv hx (prime_large X w) he h hd hs hb (rough_mem.mp hU).1)
  rw [← mul_sum,← mul_sum] at hi
  apply hi.trans
  apply (mul_le_mul_of_nonneg_left (collect hw hv hx hl he h hr)
    (mul_nonneg hd' hw.D_pos.le)).trans
  change (M+1)*D X w*((R+88)*v) ≤ _
  exact le_of_eq (by ring)

theorem norm_bound (hw : Window X (pre X)) (hz : Sized X 1)
    (he : Ends F) (h : SmoothCost 6 B F) (hD : SmoothCost 1 M F)
    (hb : 132*B ≤ Real.log (pre X))
    (hr : -harm (Real.log X) X ∅ (fun t => -|deriv F t|) 0 ≤ R*Real.log X) :
    Test.norm X (Lane.squared (rescale 1 F)) ≤ (M+1)*(R+88) := by
  have hl := hz.pre_le
  have hv := hz.large
  rw [one_mul] at hl hv
  have hi := diagonal_bound hw hv le_rfl hl he h hD.nn hD.down.bound
    (by linarith only [hb,hl]) hr
  rw [Test.norm,show rescale 1 F = fun t => F (t/1) from rfl,Lane.squared_scaled]
  rw [paired,one_mul,factor,div_mul_eq_mul_div,div_le_iff₀ hw.D_pos]
  exact hi

#print axioms collect
#print axioms diagonal_bound
#print axioms norm_bound

end EHReflect.Resolution.Localize
