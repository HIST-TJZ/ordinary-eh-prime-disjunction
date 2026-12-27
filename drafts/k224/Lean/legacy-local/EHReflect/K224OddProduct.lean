import EHReflect.K224OddActualAbs
import EHReflect.ABudgetProductExact
import EHReflect.DensitySign
namespace EHReflect.Moments
noncomputable section
open Filter MeasureTheory Set

theorem odd_product_224 {a : Parts→ℝ} {M head mixed : ℝ}
    (ha : AllTests a) (hs : SymmetricTest a) (hz : a [1]=0)
    (hh : 0 ≤ head) (hm : 0 ≤ mixed)
    (H : ∀ k i, i ≤ k → ∀ᵐ t ∂simplex k 1,
      |defect i (error (signed M a)) t| ≤ if i=0 then head else mixed) :
    productMass a 2 ≤ (20*head+15*mixed)/120 := by
  have h := odd_dual_actual_abs (signed_all ha M) (signed_sym hs M) hh hm H
  unfold centerF at h
  rw [value_single,show face [1,1,1]=0 by norm_num [face,grade],mul_zero,sub_zero] at h
  have he := odd_moment ha M (w:=ones 3) (by simp) (by simp [show Odd 3 from ⟨1,rfl⟩])
  have he' : |integralMom a [1,1,1]-a [1]| =
      |integralMom (signed M a) [1,1,1]-signed M a [1]| := he
  rw [←he',hz,sub_zero] at h
  have hp : integralMom a [1,1,1] = 120*productMass a 2 := by
    have h1 := product_moment a 2
    change integralMom a [1,1,1] = weight [1,1,1] * productMass a 2 at h1
    norm_num [weight,grade] at h1
    exact h1
  have hu := (le_abs_self (integralMom a [1,1,1])).trans h
  rw [hp] at hu
  linarith only [hu]
#print axioms odd_product_224
end
end EHReflect.Moments
