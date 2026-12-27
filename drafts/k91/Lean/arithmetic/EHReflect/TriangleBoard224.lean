import EHReflect.TriangleActual224
import EHReflect.OppCharge

noncomputable section
namespace EHReflect.Resolution.Triangle224
open Set MeasureTheory Filter Topology Short Finset Arithmetic
open scoped ContDiff
attribute [local irreducible] I
open CrossLane224 (kernel)
open MaskCross224 (maskF)

theorem joint_observed (o : Mode) (X k : ℕ) (r : ℝ) (D : Finset ℕ) (f : Parts→ℝ) :
    (∑ ij∈I×ˢI,∑ kl∈I×ˢI,(cellBill X r D f ij kl).flipObserved o X k {1}) =
      o.flipCharge X k (fun x T Y => f x*(jointPay X r D T Y)^2) := by
  simp only [cellBill,Test224.flip_plain_charge,Lane224.actual]
  simp_rw [← Mode.flip_charge_sum]
  apply congrArg (o.flipCharge X k)
  funext x T Y
  exact (joint_square_expand X r D f x T Y).symm

theorem cellBill_value (X k : ℕ) (r : ℝ) (D : Finset ℕ) (f : Parts→ℝ) (ij kl : ℕ×ℕ) :
    (cellBill X r D f ij kl).value X k {1}=
      (C ij.1 ij.2*C kl.1 kl.2*
         ((factor X*kernel (Real.log X) (primes X) (F r ij.1) (F r kl.1))*
          (factor X*kernel (Real.log X) (primes X)
           (maskF (Real.log X) (primes X) D (F r ij.2))
           (maskF (Real.log X) (primes X) D (F r kl.2)))))*probe X k f := by
  rw [cellBill,Test224.plain_value,← probe_mul]
  apply congrArg (probe X k)
  funext x
  unfold Test224.norm Lane224.kernel
  ring

theorem coeff_nn (i j : ℕ) : 0≤C i j := by unfold C; split <;> norm_num
theorem abs_coeff_sum : (∑ ij∈I×ˢI, |C ij.1 ij.2|)=1 := by
  simp_rw [abs_of_nonneg (coeff_nn _ _)]
  rw [sum_product,coeff_sum]

theorem joint_board_bound {X k : ℕ} {r δ B : ℝ} {D : Finset ℕ} {f : Parts→ℝ} {o : Mode}
    (hr : 0<r) (hr' : r≤501/1000) (hw : Window X (pre X))
    (hB : 0≤B) (hnn : ∀ x,0≤f x)
    (hf : ∀ x : Parts,x.length=k → inBox x → |f x|≤B)
    (hroom : ∀ x : Parts,x.length=k → inBox x → f x≠0 → x.sum+2*r≤1-o.loss-δ)
    (hs : Stage224 o X δ) (hD : D⊆primes X)
    (ht : (∑ i∈I×ˢI,∑ j∈I×ˢI,C i.1 i.2*C j.1 j.2*
      ((factor X*kernel (Real.log X) (primes X) (F r i.1) (F r j.1))*
       (factor X*Thin.keep D*kernel (Real.log X) (primes X)
         (maskF (Real.log X) (primes X) D (F r i.2))
         (maskF (Real.log X) (primes X) D (F r j.2)))))≤(21/10)/r^2) :
    Thin.keep D*o.flipCharge X k (fun x T Y => f x*(jointPay X r D T Y)^2)≤
      o.ratio X*((21/10)/r^2*probe X k f)+B*Test.totalError224 δ k X := by
  have hk : 0≤Thin.keep D := Thin.keep_nn (primes_mono (prime_large _ _) hD)
  have hk1 : Thin.keep D≤1 :=
    prod_le_one (fun p hp => (by norm_num : 0≤(1:ℝ)/2).trans (Thin.euler_lower ((prime_large _ _) p (hD hp))))
      (fun p _=>sub_le_self _ (by positivity))
  have harr (i j : ℕ×ℕ) (hi : i∈I×ˢI) (hj : j∈I×ˢI) :
      (cellBill X r D f i j).flipObserved o X k {1} ≤
        o.ratio X*(cellBill X r D f i j).value X k {1}+
          (|C i.1 i.2| * |C j.1 j.2| * B)*Test.totalError224 δ k X := by
    have he := (cellBill_short (D:=D) hr hr' hw.log_pos hB hf hroom hi hj).flip_estimate224 hs
    linarith only [(abs_le.mp he).2]
  rw [← joint_observed]
  have hsum := sum_le_sum (s:=I×ˢI) (fun i hi => sum_le_sum (fun j hj => harr i j hi hj))
  apply (mul_le_mul_of_nonneg_left hsum hk).trans
  -- factor the finite coefficient sums, and then pay the normalized tensor.
  have hE : (∑ i∈I×ˢI,∑ j∈I×ˢI,(|C i.1 i.2| * |C j.1 j.2| * B *Test.totalError224 δ k X))=
      B*Test.totalError224 δ k X := by
    calc
      _ = (B*Test.totalError224 δ k X)*(∑ i∈I×ˢI,∑ j∈I×ˢI,|C i.1 i.2| * |C j.1 j.2|) := by
        simp_rw [mul_sum]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← sum_mul_sum,abs_coeff_sum,one_mul,mul_one]
  have hsum2 : (∑ i∈I×ˢI,∑ j∈I×ˢI,(o.ratio X*(cellBill X r D f i j).value X k {1}+
      (|C i.1 i.2| * |C j.1 j.2| * B)*Test.totalError224 δ k X)) =
      o.ratio X*(∑ i∈I×ˢI,∑ j∈I×ˢI,(cellBill X r D f i j).value X k {1})+
      B*Test.totalError224 δ k X := by
    simp only [sum_add_distrib,← mul_sum]
    rw [hE]
  have HV : Thin.keep D*(∑ i∈I×ˢI,∑ j∈I×ˢI,(cellBill X r D f i j).value X k {1})≤
      (21/10)/r^2*probe X k f := by
    simp_rw [cellBill_value,← sum_mul]
    rw [← mul_assoc,mul_sum]
    simp_rw [mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_right ht (probe_nn hnn X k))
    apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [hsum2,mul_add,mul_left_comm (Thin.keep D)]
  exact add_le_add (mul_le_mul_of_nonneg_left HV (hs.allowed.ratio_nn X))
    (by simpa using mul_le_mul_of_nonneg_right hk1 (mul_nonneg hB (Test.totalError224_nn δ k X)))

#print axioms joint_observed
#print axioms joint_board_bound
end EHReflect.Resolution.Triangle224
