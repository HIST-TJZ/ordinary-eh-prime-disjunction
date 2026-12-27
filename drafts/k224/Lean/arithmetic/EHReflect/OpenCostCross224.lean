import EHReflect.OpenCross224
import EHReflect.Estimate224
noncomputable section
namespace EHReflect.Arithmetic.Test224
open Short Finset Pack Opened
variable {o : Mode} {δ M : ℝ} {X m k : ℕ} {K : Finset ℕ} {J : Test224}
structure ShortTest (J : Test224) (o : Mode) (X k : ℕ) (K : Finset ℕ) (δ M : ℝ) : Prop where
  set : K ⊆ insert 1 (primes X)
  nn : 0 ≤ M
  bound : ∀ z ∈ (expansion X k K).idx, |J.coeff X z| ≤ M
  support : ∀ m, (expansion X k K).Fits o X m δ (J.coeff X)

theorem ShortTest.open_cost224 (t : J.ShortTest o X k K δ M) (h : o.Room224 X m δ) :
    |J.opened o X m k K - normalVolume X m * J.main X k K| ≤
      M * (Test.cost224 δ k X * (X/m)) := by
  rw [← forecast]
  exact (expansion_bound t.set k).compare224 (expansion_valid t.set k) h
    (assigned X k m K J.side) t.nn t.bound (t.support m)


#print axioms ShortTest.open_cost224
end EHReflect.Arithmetic.Test224
