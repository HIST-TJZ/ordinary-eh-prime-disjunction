import EHReflect.LeibnizJet
import EHReflect.QuantGlue
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology Set Leibniz

def atomPoly : ℕ → ℝ → ℝ
  | 0 => atom 0
  | 1 => atom 2
  | 2 => fun x => atom 4 x - 2*atom 3 x
  | 3 => fun x => atom 6 x - 6*atom 5 x + 6*atom 4 x
  | 4 => fun x => atom 8 x - 12*atom 7 x + 36*atom 6 x - 24*atom 5 x
  | 5 => fun x => atom 10 x - 20*atom 9 x + 120*atom 8 x - 240*atom 7 x + 120*atom 6 x
  | _ => fun _ => 0

theorem atomPoly_step (n : ℕ) (hn : n < 5) (x : ℝ) :
    HasDerivAt (atomPoly n) (atomPoly (n+1) x) x := by
  interval_cases n
  · simpa [atomPoly] using atom_deriv 0 x
  · convert atom_deriv 2 x using 1; simp [atomPoly]; ring
  · convert ((atom_deriv 4 x).sub ((atom_deriv 3 x).const_mul (2:ℝ))) using 1;
      simp [atomPoly]; ring
  · convert (((atom_deriv 6 x).sub ((atom_deriv 5 x).const_mul (6:ℝ))).add
      ((atom_deriv 4 x).const_mul (6:ℝ))) using 1; simp [atomPoly]; ring
  · convert ((((atom_deriv 8 x).sub ((atom_deriv 7 x).const_mul (12:ℝ))).add
      ((atom_deriv 6 x).const_mul (36:ℝ))).sub ((atom_deriv 5 x).const_mul (24:ℝ))) using 1;
      simp [atomPoly]; ring

theorem atomPoly_eq (n : ℕ) (hn : n ≤ 5) : D n expNegInvGlue = atomPoly n := by
  induction n with
  | zero => exact atom_zero.symm
  | succ n ih =>
    rw [D, ih (by omega)]
    funext x
    exact (atomPoly_step n (by omega) x).deriv

#print axioms atomPoly_eq
end EHReflect.Resolution.ABudget
