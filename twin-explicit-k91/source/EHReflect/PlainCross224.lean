import EHReflect.LocalCross224
import EHReflect.FlipCount
noncomputable section
namespace EHReflect.Arithmetic.Test224
open Short Finset

def plain (f : Parts → ℝ) (R S : Parts → Lane224) : Test224 where
  side := true
  weight := fun x _ => f x
  left := fun x _ => R x
  right := fun x _ => S x

def purePair (R S : Lane224) := plain (fun _ => 1) (fun _ => R) (fun _ => S)

def norm (X : ℕ) (R : Lane224) := factor X * R.kernel X
def response (J : Test224) (X : ℕ) (K : Finset ℕ) (x : Parts) :=
  ∑ p ∈ K, (1/(p:ℝ))*J.weight x p*(norm X (J.left x p) * norm X (J.right x p))

theorem value_probe (J : Test224) (X k : ℕ) (K : Finset ℕ) :
    J.value X k K = probe X k (J.response X K) := by
  rw [value,main,probe,mul_sum]
  apply sum_congr rfl
  intro l _
  simp only [probeWt,response,norm,mul_sum]
  apply sum_congr rfl
  intro p _
  ring

theorem plain_value (f : Parts → ℝ) (R S : Parts → Lane224) (X k : ℕ) :
    (plain f R S).value X k {1} =
      probe X k (fun x => f x * (norm X (R x) * norm X (S x))) := by
  rw [value_probe]
  congr 1
  funext x
  simp only [plain,response,sum_singleton,Nat.cast_one,div_one,one_mul]

theorem plain_actual (f : Parts → ℝ) (R S : Parts → Lane224) (X k Y Z : ℕ) :
    (plain f R S).actual X k {1} Y Z =
      prefixSum (Real.log X) k Y fun x T =>
        f x * ((R x).actual (Real.log X) T * (S x).actual (Real.log X) Z) := by
  simp [actual,plain,residual,useY,useZ]

theorem pair_value (R S : Lane224) (X : ℕ) :
    (purePair R S).value X 0 {1} = norm X R * norm X S := by
  rw [purePair,plain_value]
  simp [probe,words,probeWt,digits]

theorem pair_actual (R S : Lane224) (X : ℕ) {Y : ℕ} (hY : Squarefree Y) (Z : ℕ) :
    (purePair R S).actual X 0 {1} Y Z = R.actual (Real.log X) Y * S.actual (Real.log X) Z := by
  rw [purePair,plain_actual,prefix_words hY]
  simp [selections,words,sum_filter,digits]

theorem pair_observed (R S : Lane224) (X : ℕ) (o : Mode) :
    (purePair R S).observed o X 0 {1} =
      o.count (board X) (fun Y Z => R.actual (Real.log X) Y * S.actual (Real.log X) Z) :=
  o.count_congr _ fun _ _ hY _ _ => pair_actual _ _ _ hY _

theorem pair_short {R S : Lane224} {A B a b δ : ℝ} {o : Mode}
    (ha : R.Controls A a) (hb : S.Controls B b) (hs : a+b ≤ 1-o.loss-δ)
    {X : ℕ} (hl : 0 < Real.log X) :
    (purePair R S).ShortTest o X 0 {1} δ (A*B) := by
  apply Local.short _ hl (singleton_subset_iff.mpr (mem_insert_self _ _)) (mul_nonneg ha.nn hb.nn)
  intro x hx _ p hp _
  have he : x = [] := List.length_eq_zero_iff.mp hx
  have hp' := mem_singleton.mp hp
  subst x p
  exact ⟨A,B,a,b,ha,hb,by simp [purePair,plain],by simpa [coord] using hs⟩

theorem plain_charge (o : Mode) (X k : ℕ) (f : Parts → ℝ) (R S : Parts → Lane224) :
    (plain f R S).observed o X k {1} = o.charge X k fun x T Z =>
      f x * ((R x).actual (Real.log X) T * (S x).actual (Real.log X) Z) := by
  rw [observed,Mode.charge]
  apply congrArg (o.count (board X))
  funext Y Z
  exact plain_actual _ _ _ _ _ _ _

theorem flip_plain_charge (o : Mode) (X k : ℕ) (f : Parts → ℝ) (R S : Parts → Lane224) :
    (plain f R S).flipObserved o X k {1} = o.flipCharge X k fun x T Z =>
      f x * ((R x).actual (Real.log X) T * (S x).actual (Real.log X) Z) := by
  rw [flipObserved,Mode.flipCharge]
  apply congrArg (o.count (board X))
  funext Y Z
  exact plain_actual _ _ _ _ _ _ _


#print axioms plain_charge
#print axioms flip_plain_charge
end EHReflect.Arithmetic.Test224
