import EHReflect.FrozenMask91
noncomputable section
namespace EHReflect.Arithmetic.Mask91
open Finset Limit Filter Topology MeasureTheory Set Moments
open scoped Classical

def reciprocalPay (tau : ℝ) (q : Parts → ℝ) (l : Parts) := q l/max (tau/2) (greatest l)
def naturalRef (tau : ℝ) (q : Parts → ℝ) :=
  ∑ k∈range ⌈1/tau⌉₊,natInt k (tau/2) 1 (reciprocalPay tau q)

theorem reciprocal_cont {tau : ℝ} (ht : 0<tau) {q : Parts → ℝ} (hq : Continuous q) :
    Continuous (reciprocalPay tau q) :=
  hq.div (continuous_const.max greatest_cont) (fun _=>((by positivity : 0<tau/2).trans_le (le_max_left _ _)).ne')

theorem density_full {u : ℝ} {l : Parts} (h : ∀ x∈l,u<x) :
    density u l=1/l.prod := by
  induction l with
  | nil => simp [density]
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    rw [density_cons,densityAtom,sieveGate,if_pos h.1,ih h.2,List.prod_cons]
    rw [one_div_mul_one_div]

theorem natural_point {tau : ℝ} (ht : 0<tau) (ht' : tau≤1) {k : ℕ} {q : Parts → ℝ}
    (hq : ∀ l,0≤q l) {l : Parts} (hl : l.length=k+1) :
    invMaxPay tau k q l ≤ density (tau/2) l*reciprocalPay tau q l/((k+1).factorial:ℝ) := by
  by_cases hr : least l≤tau/2
  · rw [invMaxPay,refPay,roughClip_zero ht hr,zero_mul,zero_div,zero_div]
    exact div_nonneg (mul_nonneg (density_nonneg (by positivity) _) (div_nonneg (hq _) (by
      exact (by positivity : 0≤tau/2).trans (le_max_left _ _)))) (by positivity)
  have hrough := lt_of_not_ge hr
  have he : ∀ x∈l,tau/2<x := by
    intro x hx
    exact (least_gt (show tau/2<1 by linarith)).mp hrough x hx
  have hp : 0<l.prod := pos_product (fun x hx=>(by positivity : 0<tau/2).trans (he x hx))
  rw [invMaxPay,refPay,denom_exact ht ht' hl hrough.le,density_full he,reciprocalPay]
  have hP : 0 < max (tau/2) (greatest l) := (by positivity : 0<tau/2).trans_le (le_max_left _ _)
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_of_le_one_left (hq _) (roughClip_le _ _)) (by positivity)) hP.le).trans_eq ?_
  simp only [div_eq_mul_inv]
  <;> ring

theorem natural_rank {tau : ℝ} (ht : 0<tau) (ht' : tau≤1) (k : ℕ) {q : Parts → ℝ}
    (hc : Continuous q) (hq : ∀ l,0≤q l) :
    (∫ l,invMaxPay tau k q l ∂simplex k 1) ≤ natInt k (tau/2) 1 (reciprocalPay tau q) := by
  unfold natInt
  rw [←integral_div]
  apply integral_mono_ae
  · exact (continuous_STest (invMaxPay_cont ht k hc) _).integrable le_rfl
  · exact (((density_test (show 0<tau/2 by positivity) _).mul
      (continuous_STest (reciprocal_cont ht hc) _)).integrable le_rfl).div_const _
  filter_upwards [simplex_ae k 1] with l hl
  exact natural_point ht ht' hq hl.1

theorem natural_bound {tau : ℝ} (ht : 0<tau) (ht' : tau≤1) {q : Parts → ℝ}
    (hc : Continuous q) (hq : ∀ l,0≤q l) :
    clippedRef tau q ≤ naturalRef tau q :=
  sum_le_sum fun k _=>natural_rank ht ht' k hc hq

#print axioms natural_bound
end EHReflect.Arithmetic.Mask91
