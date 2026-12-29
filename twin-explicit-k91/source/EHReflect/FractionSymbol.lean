import EHReflect.FractionFold
import EHReflect.FractionTerms

/-! Pass from rectangle coefficients to the polynomial acted on by the kernel. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def symbol (n : ℕ) (x y : ℝ) :=
  fold n (fun i j => b i j * term i x * term j y)

theorem symbolCont {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (n : ℕ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => symbol n (f a) (g a)) := by
  unfold symbol fold
  exact continuous_finset_sum _ fun _ _ =>
    (continuous_const.mul ((termCont _).comp hf)).mul ((termCont _).comp hg)

theorem raiseX (n : ℕ) (x y : ℝ) :
    x * symbol n x y = fold (n+1) (fun i j => (i:ℝ)*left i j * term i x * term j y) := by
  rw [symbol,fold_mul,fold_x,left,Nat.cast_zero,zero_mul,zero_mul,zero_mul,zero_add]
  apply fold_congr
  intro i j _
  rw [left,Nat.cast_succ]
  linear_combination (b i j * term j y) * term_succ i x

theorem raiseY (n : ℕ) (x y : ℝ) :
    y * symbol n x y = fold (n+1) (fun i j => (j:ℝ)*right i j * term i x * term j y) := by
  rw [symbol,fold_mul,fold_y,right,Nat.cast_zero,zero_mul,zero_mul,zero_mul,zero_add]
  apply fold_congr
  intro i j _
  rw [right,Nat.cast_succ]
  linear_combination (b i j * term i x) * term_succ j y

theorem raised (n : ℕ) (x y : ℝ) :
    (x+y)*symbol n x y = fold (n+1) (fun i j =>
      ((i:ℝ)*left i j+(j:ℝ)*right i j)*term i x*term j y) := by
  rw [add_mul,raiseX,raiseY,← fold_add]
  apply fold_congr
  intro i j _
  ring

def xSum (n : ℕ) (x y : ℝ) :=
  fold (n+1) (fun i j => (∑ k ∈ range (i-1), b k j)*term i x*term j y)

def ySum (n : ℕ) (x y : ℝ) :=
  fold (n+1) (fun i j => (∑ k ∈ range (j-1), b i k)*term i x*term j y)

theorem spread (n : ℕ) (x y : ℝ) :
    (x+y)*symbol n x y = tilt*(term (n+1) (x+y) + xSum n x y - ySum n x y) := by
  have hv : term (n+1) (x+y) = fold (n+1) (fun i j => term i x*term j y) :=
    term_add _ _ _
  rw [raised,hv,xSum,ySum,← fold_add,← fold_sub,fold_mul]
  apply fold_congr
  intro i j h
  rw [flux (show 0 < i+j by omega)]
  ring

theorem value (n : ℕ) (x y : ℝ) :
    (x+y)*symbol n x y = fold (n+1) (fun i j =>
      ((i:ℝ)*u i*v j+tilt*u i*pre j)*term i x*term j y) := by
  rw [raised]
  apply fold_congr
  intro i j _
  rw [coefficient]

#print axioms symbolCont
#print axioms raiseX
#print axioms raiseY
#print axioms raised
#print axioms spread
#print axioms value
end EHReflect.Fractional
