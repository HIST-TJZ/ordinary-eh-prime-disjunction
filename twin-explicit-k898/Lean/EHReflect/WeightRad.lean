import EHReflect.SharpConclusion

/-! Work directly in binary exponents. The two analytic widths need not be powers of a common large carrier. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

variable {m p t u w G q L r a i n : ℕ} {ρ : ℝ}

def posIndex (p : ℕ) := (2:ℕ)^(64*p)
def sieve (u : ℕ) := Four.dy u/400

theorem pairGe (h : 1 ≤ m) : 2 ≤ (2:ℕ)^m :=
  le_trans (pow_one _).symm.le (pow_le_pow_right₀ (by decide) h)

theorem indexGe (hp : 1 ≤ p) : 64 ≤ posIndex p :=
  le_trans (by decide : 64 ≤ (2:ℕ)^6) (pow_le_pow_right₀ (by decide) (by omega))

theorem radius (m : ℕ) : rad (2^m) = Four.dy m := by
  rw [rad,Four.dy,one_div,one_div,inv_pow,Nat.cast_pow,Nat.cast_ofNat]

theorem indexWidth (p : ℕ) : rad (posIndex p) = width (2^p) := by
  rw [posIndex,radius,width,radius,Four.dy,Four.dy,← pow_mul,Nat.mul_comm]

theorem wide (m : ℕ) : Up 2 (width (2^m)) (-(64:ℤ)*m) := by
  rw [width,radius]; exact ((upDy m).pow 64).raise (by norm_num;omega)

theorem deep (m : ℕ) : Down 2 (width (2^m)) (-(64:ℤ)*m) := by
  rw [width,radius]; exact ((downDy m).pow 64).lower (by norm_num;omega)

theorem bandHi (m : ℕ) : Up 2 (band (2^m)) (-(50:ℤ)*m) := by
  rw [band,radius]; exact ((upDy m).pow 50).raise (by norm_num;omega)

theorem bandLo (m : ℕ) : Down 2 (band (2^m)) (-(50:ℤ)*m) := by
  rw [band,radius]; exact ((downDy m).pow 50).lower (by norm_num;omega)

theorem switch (hm : 1 ≤ m) : Down 2 (switchWindow (band (2^m))) (-50*(m:ℤ)-1) := by
  have hp := band_pos (pairGe hm)
  have hs := (switchWindow_bounds hp (band_limit (pairGe hm))).2.1
  have hi := (bandLo m).div (upBase le_rfl) (by norm_num)
  exact ⟨le_rfl,hi.lo.trans (by linarith only [hp,hs])⟩

theorem sieveLo (u : ℕ) : Down 2 (sieve u) (-(u:ℤ)-9) :=
  (downDy u).div (up2 400 9 (by norm_num) (by norm_num)) (by norm_num)

theorem sieveHi (u : ℕ) : Up 2 (sieve u) (-(u:ℤ)) :=
  ⟨le_rfl,(sieveLo u).pos.le,(div_le_self (Four.dy_pos u).le
    (by norm_num : (1:ℝ) ≤ 400)).trans (upDy u).hi⟩

#print axioms pairGe
#print axioms indexGe
#print axioms indexWidth
#print axioms wide
#print axioms deep
#print axioms bandHi
#print axioms bandLo
#print axioms switch
#print axioms sieveLo
#print axioms sieveHi
end EHReflect.Resolution.Weighted
