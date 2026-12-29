import EHReflect.TensorBound224
import EHReflect.MaskCross224

noncomputable section
namespace EHReflect.Arithmetic.TensorActual224
open Finset Short
open Tensor224 (feature kernel_diag)
open TensorBound224 (featureGram tensorFeature tensor_feature_bound qform_feature)

theorem product_gram {ι κ υ ν : Type*} (U : Finset υ) (V : Finset ν)
    (w : υ→ℝ) (z : ν→ℝ) (a : ι→υ→ℝ) (b : κ→ν→ℝ) (i k : ι×κ) :
    featureGram (U×ˢV) (fun p=>w p.1*z p.2) (fun q p=>a q.1 p.1*b q.2 p.2) i k =
      featureGram U w a i.1 k.1*featureGram V z b i.2 k.2 := by
  unfold featureGram
  rw [sum_product,sum_mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

theorem tensor_identity {ι κ υ ν : Type*}
    (I : Finset ι) (J : Finset κ) (U : Finset υ) (V : Finset ν)
    (w : υ→ℝ) (z : ν→ℝ) (a : ι→υ→ℝ) (b : κ→ν→ℝ) (C : ι→κ→ℝ) :
    (∑ i∈I×ˢJ,∑ k∈I×ˢJ,C i.1 i.2*C k.1 k.2*
      (featureGram U w a i.1 k.1*featureGram V z b i.2 k.2)) =
      tensorFeature I J U V w z a b C := by
  simp_rw [← product_gram U V w z a b]
  rw [qform_feature]
  unfold tensorFeature
  rw [sum_product]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [sum_product]
  congr 1
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem weighted_kernel_diag {P : Finset ℕ} (hP : Primes P) (v W : ℝ) (F G : ℝ→ℝ) :
    W*CrossLane224.kernel v P F G =
      featureGram P.powerset (fun u=>W*tot u) (fun (H : ℝ→ℝ) u=>feature v P H u) F G := by
  rw [kernel_diag hP]
  unfold featureGram
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  ring

theorem actual_tensor_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    {P Q : Finset ℕ} (hP : Primes P) (hQ : Primes Q)
    (v W Z : ℝ) (hW : 0≤W) (hZ : 0≤Z)
    (F : ι→ℝ→ℝ) (G : κ→ℝ→ℝ) (C : ι→κ→ℝ)
    (d : ι→ℝ) (e : κ→ℝ) (hd : ∀ i∈I,0≤d i)
    (ha : ∀ c : ι→ℝ,
      W*(∑ i∈I,∑ k∈I,c i*c k*CrossLane224.kernel v P (F i) (F k))≤∑ i∈I,(c i)^2*d i)
    (hb : ∀ c : κ→ℝ,
      Z*(∑ j∈J,∑ l∈J,c j*c l*CrossLane224.kernel v Q (G j) (G l))≤∑ j∈J,(c j)^2*e j) :
    (∑ i∈I×ˢJ,∑ k∈I×ˢJ,C i.1 i.2*C k.1 k.2*
      ((W*CrossLane224.kernel v P (F i.1) (F k.1))*(Z*CrossLane224.kernel v Q (G i.2) (G k.2))))≤
      ∑ i∈I,∑ j∈J,(C i j)^2*d i*e j := by
  let A := fun i u => feature v P (F i) u
  let B := fun j u => feature v Q (G j) u
  let w := fun u => W*tot u
  let z := fun u => Z*tot u
  have hA (i k) : W*CrossLane224.kernel v P (F i) (F k)=featureGram P.powerset w A i k :=
    weighted_kernel_diag hP v W _ _
  have hB (j l) : Z*CrossLane224.kernel v Q (G j) (G l)=featureGram Q.powerset z B j l :=
    weighted_kernel_diag hQ v Z _ _
  simp_rw [hA,hB]
  rw [tensor_identity]
  refine tensor_feature_bound I J P.powerset Q.powerset w z A B C d e
    (fun u hu => mul_nonneg hW (tot_nn (primes_mono hP (mem_powerset.mp hu))))
    (fun u hu => mul_nonneg hZ (tot_nn (primes_mono hQ (mem_powerset.mp hu)))) hd ?_ ?_
  · intro c
    have hh := ha c
    rw [mul_sum] at hh
    simp_rw [mul_sum] at hh
    have he : (∑ i∈I,∑ j∈I,W*(c i*c j*CrossLane224.kernel v P (F i) (F j)))=
        ∑ i∈I,∑ j∈I,c i*c j*featureGram P.powerset w A i j := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [← hA]
      ring
    rw [he,qform_feature] at hh
    exact hh
  · intro c
    have hh := hb c
    rw [mul_sum] at hh
    simp_rw [mul_sum] at hh
    have he : (∑ i∈J,∑ j∈J,Z*(c i*c j*CrossLane224.kernel v Q (G i) (G j)))=
        ∑ i∈J,∑ j∈J,c i*c j*featureGram Q.powerset z B i j := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [← hB]
      ring
    rw [he,qform_feature] at hh
    exact hh

#print axioms actual_tensor_bound
end EHReflect.Arithmetic.TensorActual224
