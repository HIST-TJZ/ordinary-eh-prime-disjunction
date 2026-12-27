import EHReflect.ThinMask
import EHReflect.LaneControl

noncomputable section
namespace EHReflect.Arithmetic.CrossLane224
open Short Finset Pack Opened

def term (F G : ℝ→ℝ) (L : ℝ) (z : Slots) := Lane.piece F L z.1*Lane.piece G L z.2

def actual (F G : ℝ→ℝ) (L : ℝ) (Y : ℕ) := sieve L F Y*sieve L G Y

def kernel (v : ℝ) (P : Finset ℕ) (F G : ℝ→ℝ) :=
  ∑ S∈P.powerset, ∑ T∈P.powerset,
    (-1:ℝ)^S.card * (-1:ℝ)^T.card / Short.val (S ∪ T) *
    F (part v (Short.val S)) * G (part v (Short.val T))

theorem self (v : ℝ) (P : Finset ℕ) (F : ℝ→ℝ) :
    kernel v P F F = squareKernel v P F := rfl

theorem actual_sum (F G : ℝ→ℝ) (L : ℝ) (Y : ℕ) :
    actual F G L Y=∑ z∈Lane.pairs Y.primeFactors,term F G L z := by
  rw [actual,Lane.pairs,sum_product,sieve_expansion,sieve_expansion,sum_mul_sum]
  rfl

theorem kernel_sum (F G : ℝ→ℝ) (X : ℕ) :
    kernel (Real.log X) (primes X) F G=∑ z∈(slots X).idx,term F G (Real.log X) z*(slots X).wt z := by
  simp only [slots,sum_product,kernel]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro T _
  rw [term,Lane.piece,Lane.piece,Pack.inverse]
  ring

structure Controls (F G : ℝ→ℝ) (B b : ℝ) : Prop where
  nn : 0≤B
  bound : ∀ L,0<L → ∀ z : Slots, |term F G L z|≤B
  support : ∀ L,0<L → ∀ z : Slots, Primes (total z) → term F G L z≠0 →
    part L (Short.val (total z))≤b

theorem cross_ctrl {F G : ℝ→ℝ} {A B a b : ℝ}
    (hf : ∀ x,0≤x → |F x|≤A) (hg : ∀ x,0≤x → |G x|≤B)
    (hF : ∀ x,a<x → F x=0) (hG : ∀ x,b<x → G x=0) :
    Controls F G (A*B) (a+b) where
  nn := mul_nonneg ((abs_nonneg _).trans (hf 0 le_rfl)) ((abs_nonneg _).trans (hg 0 le_rfl))
  bound L hL z := by
    rw [term,abs_mul,Lane.piece_abs,Lane.piece_abs]
    exact mul_le_mul (hf _ (part_nn hL _)) (hg _ (part_nn hL _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hf 0 le_rfl))
  support L hL z hp hs := by
    unfold term at hs
    exact (Lane.part_union hL hp).trans (add_le_add
      (Lane.piece_support hF (left_ne_zero_of_mul hs))
      (Lane.piece_support hG (right_ne_zero_of_mul hs)))

theorem kernel_swap (v : ℝ) (P : Finset ℕ) (F G : ℝ→ℝ) :
    kernel v P F G=kernel v P G F := by
  unfold kernel
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro T _
  rw [union_comm T S]
  ring

theorem kernel_sum_left {ι : Type*} (J : Finset ι) (v : ℝ) (P : Finset ℕ)
    (F : ι→ℝ→ℝ) (G : ℝ→ℝ) (c : ι→ℝ) :
    kernel v P (fun x => ∑ i∈J,c i*F i x) G =
      ∑ i∈J,c i*kernel v P (F i) G := by
  simp only [kernel,mul_sum,sum_mul]
  conv_lhs =>
    arg 2
    ext S
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro T _
  ring

theorem kernel_sum_right {ι : Type*} (J : Finset ι) (v : ℝ) (P : Finset ℕ)
    (F : ℝ→ℝ) (G : ι→ℝ→ℝ) (c : ι→ℝ) :
    kernel v P F (fun x => ∑ i∈J,c i*G i x) =
      ∑ i∈J,c i*kernel v P F (G i) := by
  rw [kernel_swap,kernel_sum_left]
  apply sum_congr rfl
  intro i _
  rw [kernel_swap]

theorem gram_form {ι : Type*} (J : Finset ι) (v : ℝ) (P : Finset ℕ)
    (F : ι→ℝ→ℝ) (c : ι→ℝ) :
    (∑ i∈J,∑ j∈J,c i*c j*kernel v P (F i) (F j)) =
       squareKernel v P (fun x => ∑ i∈J,c i*F i x) := by
  rw [← self,kernel_sum_left]
  apply sum_congr rfl
  intro i _
  rw [kernel_sum_right,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem gram_psd {ι : Type*} (J : Finset ι) (v : ℝ) {P : Finset ℕ} (hP : Primes P)
    (F : ι→ℝ→ℝ) (c : ι→ℝ) :
    0≤∑ i∈J,∑ j∈J,c i*c j*kernel v P (F i) (F j) := by
  rw [gram_form]
  exact Short.square_nn hP _ _

end EHReflect.Arithmetic.CrossLane224
