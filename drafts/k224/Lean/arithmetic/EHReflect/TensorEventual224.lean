import EHReflect.TensorActual224
import EHReflect.Cell224

noncomputable section
namespace EHReflect.Arithmetic.TensorEventual224
open Set MeasureTheory Filter Topology Short Finset
open scoped ContDiff
open CrossLane224 (kernel gram_form)
open MaskCross224 (maskF mask_cross)
open TensorActual224 (actual_tensor_bound)

theorem energy_nn (F : ℝ→ℝ) : 0≤energy497 F :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _=>sq_nonneg _

theorem joint_eventual {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (F : ι→ℝ→ℝ) (G : κ→ℝ→ℝ) (B : ι→ℝ) (B' : κ→ℝ) {η : ℝ}
    (hη : 0<η)
    (hc : ∀ i∈I,SmoothCost 6 (B i) (F i)) (hc' : ∀ j∈J,SmoothCost 6 (B' j) (G j))
    (he : ∀ i∈I,Ends (F i)) (he' : ∀ j∈J,Ends (G j))
    (hd : ∀ i∈I,ContDiff ℝ 1 (F i)) (hd' : ∀ j∈J,ContDiff ℝ 1 (G j))
    (ho : ∀ i∈I,∀ k∈I,i≠k → ∀ x∈Set.Icc (0:ℝ) 1,deriv (F i) x*deriv (F k) x=0)
    (ho' : ∀ j∈J,∀ l∈J,j≠l → ∀ x∈Set.Icc (0:ℝ) 1,deriv (G j) x*deriv (G l) x=0) :
    ∀ᶠ X : ℕ in atTop,∀ D⊆large X (pre X),∀ C : ι→κ→ℝ,
      (∑ i∈I×ˢJ,∑ k∈I×ˢJ,C i.1 i.2*C k.1 k.2*
        ((factor X*kernel (Real.log X) (large X (pre X)) (F i.1) (F k.1))*
         (factor X*EHReflect.Resolution.Thin.keep D*
           kernel (Real.log X) (large X (pre X))
             (maskF (Real.log X) (large X (pre X)) D (G i.2))
             (maskF (Real.log X) (large X (pre X)) D (G k.2)))))≤
      ∑ i∈I,∑ j∈J,(C i j)^2*(energy497 (F i)+η)*(energy497 (G j)+η) := by
  filter_upwards [window_eventual,Gram224.form_all_coeff I F B hη hc he hd ho,
    Gram224.form_all_coeff J G B' hη hc' he' hd' ho'] with X hw hF hG D hD C
  let P := large X (pre X)
  have hp : Primes P := prime_large _ _
  have hq : Primes (P\D) := primes_mono hp sdiff_subset
  have hK : 0≤EHReflect.Resolution.Thin.keep D :=
    EHReflect.Resolution.Thin.keep_nn (primes_mono hp hD)
  have hfac := (factor_pos hw).le
  have hA : ∀ c : ι→ℝ, factor X*(∑ i∈I,∑ k∈I,c i*c k*kernel (Real.log X) P (F i) (F k))≤
      ∑ i∈I,(c i)^2*(energy497 (F i)+η) := hF
  have hB : ∀ c : κ→ℝ, factor X*EHReflect.Resolution.Thin.keep D*
      (∑ j∈J,∑ l∈J,c j*c l*kernel (Real.log X) (P\D) (G j) (G l))≤
      ∑ j∈J,(c j)^2*(energy497 (G j)+η) := by
    intro c
    have H := hG c
    unfold Gram224.form at H
    have hh := EHReflect.Resolution.Thin.erase_square hp hD (Real.log X) (fun x=>∑ j∈J,c j*G j x)
    rw [← gram_form J,← gram_form J] at hh
    exact (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh hfac : _≤_).trans H
  simp_rw [mask_cross (P:=large X (pre X)) (D:=D) hp hw.log_pos]
  exact actual_tensor_bound I J hp hq _ _ _ hfac (mul_nonneg hfac hK) F G C _ _
    (fun i _=>add_nonneg (energy_nn _) hη.le) hA hB

#print axioms joint_eventual
end EHReflect.Arithmetic.TensorEventual224
