import EHReflect.LeibnizRow

/-! Product rule at every order. Only the term with no derivatives on the first input is left unexpanded. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology Set

def D : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0,F => F
  | n+1,F => deriv (D n F)

def sequence (f : ℝ → ℝ) (x : ℝ) (k : ℕ) := D k f x

def HasTower (f : ℝ → ℝ) : Prop := ∀ n x, HasDerivAt (D n f) (D (n+1) f x) x

variable {f g : ℝ → ℝ}

theorem Dnext (n : ℕ) (f : ℝ → ℝ) : D n (deriv f) = D (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [D,ih]; rfl

theorem continuousD (h : HasTower f) (n : ℕ) : Continuous (D n f) :=
  continuous_iff_continuousAt.mpr fun t => (h _ t).continuousAt

theorem rowDiff (hf : HasTower f) (hg : HasTower g) (n i j : ℕ) (x : ℝ) :
    HasDerivAt (fun t => row (sequence f t) (sequence g t) n i j)
      (row (sequence f x) (sequence g x) (n+1) i j) x := by
  induction n generalizing i j with
  | zero => exact (hf i x).mul (hg j x)
  | succ n ih => exact (ih (i+1) j).add (ih i (j+1))

theorem productD (hf : HasTower f) (hg : HasTower g) (n : ℕ) :
    D n (fun x => f x*g x) = fun x => row (sequence f x) (sequence g x) n 0 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [D,ih]
    funext x
    exact (rowDiff hf hg n 0 0 x).deriv

theorem leadingD (hf : HasTower f) (hg : HasTower g) (n : ℕ) (x : ℝ) :
    D n (fun z => f z*g z) x = f x*D n g x + tail (sequence f x) (sequence g x) n 0 := by
  simp only [productD hf hg,leading,zero_add]
  rfl

#print axioms Dnext
#print axioms continuousD
#print axioms rowDiff
#print axioms productD
#print axioms leadingD

end EHReflect.Resolution.Leibniz
