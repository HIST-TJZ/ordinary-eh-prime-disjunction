import EHReflect.Tensor224
import EHReflect.Gram224

noncomputable section
namespace EHReflect.Arithmetic.TensorBound224
open Finset Short
open Tensor224 (feature kernel_diag)

def featureGram {ι υ : Type*} (U : Finset υ) (w : υ→ℝ) (a : ι→υ→ℝ) (i j : ι) :=
  ∑ u∈U,w u*a i u*a j u

theorem qform_feature {ι υ : Type*} (I : Finset ι) (U : Finset υ) (w : υ→ℝ) (a : ι→υ→ℝ) (c : ι→ℝ) :
    (∑ i∈I,∑ j∈I,c i*c j*featureGram U w a i j)=
      ∑ u∈U,w u*(∑ i∈I,c i*a i u)^2 := by
  simp only [featureGram,sq,sum_mul_sum,mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro i _
  simp_rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

def tensorFeature {ι κ υ ν : Type*}
    (I : Finset ι) (J : Finset κ) (U : Finset υ) (V : Finset ν)
    (w : υ→ℝ) (z : ν→ℝ) (a : ι→υ→ℝ) (b : κ→ν→ℝ) (C : ι→κ→ℝ) :=
  ∑ u∈U,∑ v∈V,w u*z v*(∑ i∈I,∑ j∈J,C i j*a i u*b j v)^2

theorem tensor_feature_bound {ι κ υ ν : Type*}
    (I : Finset ι) (J : Finset κ) (U : Finset υ) (V : Finset ν)
    (w : υ→ℝ) (z : ν→ℝ) (a : ι→υ→ℝ) (b : κ→ν→ℝ) (C : ι→κ→ℝ)
    (d : ι→ℝ) (e : κ→ℝ) (hw : ∀ u∈U,0≤w u) (hz : ∀ v∈V,0≤z v)
    (hd : ∀ i∈I,0≤d i)
    (ha : ∀ c : ι→ℝ, (∑ u∈U,w u*(∑ i∈I,c i*a i u)^2)≤∑ i∈I,(c i)^2*d i)
    (hb : ∀ c : κ→ℝ, (∑ v∈V,z v*(∑ j∈J,c j*b j v)^2)≤∑ j∈J,(c j)^2*e j) :
    tensorFeature I J U V w z a b C≤∑ i∈I,∑ j∈J,(C i j)^2*d i*e j := by
  unfold tensorFeature
  rw [sum_comm]
  calc
    _ = ∑ v∈V,z v*(∑ u∈U,w u*(∑ i∈I,(∑ j∈J,C i j*b j v)*a i u)^2) := by
      simp_rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro u _
      have hh : (∑ i∈I,∑ j∈J,C i j*a i u*b j v) = ∑ i∈I,∑ j∈J,C i j*b j v*a i u := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
      rw [hh]
      ring
    _ ≤ ∑ v∈V,z v*(∑ i∈I,(∑ j∈J,C i j*b j v)^2*d i) := by
      apply sum_le_sum
      intro v hv
      exact mul_le_mul_of_nonneg_left (ha _) (hz v hv)
    _ = ∑ i∈I,d i*(∑ v∈V,z v*(∑ j∈J,C i j*b j v)^2) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro v _
      ring
    _ ≤ ∑ i∈I,d i*(∑ j∈J,(C i j)^2*e j) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hb _) (hd i hi)
    _ = _ := by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

#print axioms tensor_feature_bound
end EHReflect.Arithmetic.TensorBound224
