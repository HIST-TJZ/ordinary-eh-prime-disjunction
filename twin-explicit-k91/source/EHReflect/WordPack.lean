import EHReflect.PackMap
import EHReflect.OnePrime

/-! An arbitrary fixed number of prefix primes, with replacement
in the product model and without replacement on the integer side. -/
noncomputable section
namespace EHReflect.Arithmetic.Pack
open Short Finset Classical

def seqWt (l : List ℕ) : ℝ := (l.map fun p => 1/(p:ℝ)).prod

def forward (X k : ℕ) : Pack (List ℕ) where
  idx := words (primes X) k
  supp := List.toFinset
  wt := seqWt
  ok := List.Nodup
  tag := id

def forwardCost (X : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => combine X (1+logOne X) (forwardCost X k)

theorem forward_slow (k : ℕ) : Slow (fun X => forwardCost X k) := by
  induction k with
  | zero => exact Slow.constant 1
  | succ k ih => exact combine_slow ((Slow.constant 1).plus Slow.log) ih

theorem letters_send (X k : ℕ) :
    Send ((point (primes X)).times (forward X k)) (forward X (k+1)) letters where
  image := rfl
  inj := letters_inj
  supp z hz := by
    have hp : z.1 ∈ primes X := (mem_product.mp hz).1
    ext p
    simp [forward,letters,times,point,foot_eq hp]
  wt _ _ := rfl
  ok z hz := by
    have hp : z.1 ∈ primes X := (mem_product.mp hz).1
    simp [forward,letters,times,point,foot_eq hp,and_comm]
  tag _ _ := rfl

theorem forward_properties (X k : ℕ) :
    (forward X k).Valid X k ∧ (forward X k).Bound X (forwardCost X k) := by
  induction k with
  | zero =>
    constructor
    · constructor
      · simp [forward,words]
      · simp [forward,words,seqWt,Short.val]
      · exact Function.injective_id.injOn
      · simp [forward,words]
      · simp [forward,words]
    · constructor
      · simp [forward,words,seqWt]
      · simp [forward,words,seqWt,forwardCost]
      · intro p _
        simp [forward,words,forwardCost]
      · simp [forward,words,forwardCost]
  | succ k ih =>
    have h := point_valid (subset_insert 1 (primes X))
    have g := point_bound (subset_insert 1 (primes X))
    have hv := (letters_send X k).valid (h.times ih.1)
    rw [add_comm 1 k] at hv
    exact ⟨hv,(letters_send X k).bound (g.times h ih.2)⟩

#print axioms forward_properties
end EHReflect.Arithmetic.Pack
