import EHReflect.K497Pascal
import EHReflect.ABudgetRateJet
import EHReflect.K497WideProfile
noncomputable section
namespace EHReflect.Resolution.K497
open Polynomial Set Real ABudget Leibniz Radius
set_option maxHeartbeats 2000000
theorem atomTower : HasTower expNegInvGlue := by
  intro n x
  rw [show D n expNegInvGlue = _ from funext (atomJet n)]
  rw [atomJet (n+1)]
  exact expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (atomPoly n) x

theorem tower_add_D {f g : ℝ→ℝ} (hf : HasTower f) (hg : HasTower g) (n : ℕ) :
    D n (fun x=>f x+g x) = fun x=>D n f x+D n g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [D,ih]
    funext x
    exact ((hf n x).add (hg n x)).deriv

theorem addTower {f g : ℝ→ℝ} (hf : HasTower f) (hg : HasTower g) :
    HasTower (fun x=>f x+g x) := by
  intro n x
  rw [tower_add_D hf hg,tower_add_D hf hg]
  exact (hf n x).add (hg n x)

theorem exactDenD (n : ℕ) (x : ℝ) :
    D n Sharp.den x = D n expNegInvGlue x+(-1:ℝ)^n*D n expNegInvGlue (1-x) := by
  have he : Sharp.den = fun t=>expNegInvGlue t+expNegInvGlue ((-1:ℝ)*t+1) := by
    funext t;unfold Sharp.den;congr 2;ring
  rw [he,tower_add_D atomTower (affineCompTower atomTower _ _),D_affineComp atomTower]
  ring

theorem den_first_one (x : ℝ) : |D 1 Sharp.den x|≤1 := by
  change |deriv Sharp.den x|≤1
  rw [(Sharp.den_deriv x).deriv]
  exact Sharp.alt_bound x

theorem smooth_from_tower {F : ℝ→ℝ} (hF : HasTower F) {n : ℕ} {B : ℝ}
    (h : ∀ i≤n,∀ x≥0,|D i F x|≤B) : SmoothCost n B F := by
  induction n generalizing F with
  | zero =>
    exact ⟨continuous_iff_continuousAt.mpr (fun x=>(hF 0 x).continuousAt),h 0 le_rfl⟩
  | succ n ih =>
    refine ⟨h 0 (by omega),D 1 F,hF 0, ?_⟩
    apply ih
    · intro k x
      have hh := hF (k+1) x
      change HasDerivAt (D k (deriv F)) (D (k+1) (deriv F) x) x
      rw [Dnext,Dnext]
      exact hh
    · intro i hi x hx
      change |D i (deriv F) x|≤B
      rw [Dnext]
      exact h (i+1) (by omega) x hx
#print axioms exactDenD
#print axioms smooth_from_tower
end EHReflect.Resolution.K497
