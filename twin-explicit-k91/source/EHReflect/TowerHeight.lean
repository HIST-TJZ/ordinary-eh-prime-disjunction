import EHReflect.TowerBills

/-! Bounding the index with powers alone. All comparisons are symbolic in L. -/
noncomputable section
namespace EHReflect.Resolution.Tower
open Path Arithmetic Limit Short

def denominator (L : ℕ) : ℕ := 2^(2^(2^(2*L)))
def levelExp (L : ℕ) : ℕ := 9+depth L*660

theorem binaryGrowth {L : ℕ} (h : 32 ≤ L) : 10+42240*L ≤ 2^L := by
  induction L, h using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

theorem expBound {L : ℕ} (h : 6050 ≤ L) : levelExp L + 1 ≤ 2^(2*L) := by
  have hp : 1 ≤ (2:ℕ)^L := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hh := Nat.mul_le_mul_right (2^L) (binaryGrowth (by omega : 32 ≤ L))
  rw [two_mul,pow_add,levelExp,depth]
  exact le_trans (by nlinarith only [hp]) hh

theorem resolutionEq (L : ℕ) : resolution L = 2^(2^levelExp L) := by
  rw [resolution,stepIndex,micro,carrier,← pow_mul,← pow_mul,levelExp,pow_add]
  congr 1
  ring

theorem levelBound {L : ℕ} (h : 6050 ≤ L) : 2*resolution L+2 ≤ denominator L := by
  have hd : 2 ≤ (2:ℕ)^levelExp L :=
    le_trans (by decide : 2 ≤ (2:ℕ)^9)
      (pow_le_pow_right₀ (by decide) (Nat.le_add_right 9 _))
  have hh : 2^levelExp L+2 ≤ (2:ℕ)^(2^(2*L)) := by
    refine le_trans ?_ (pow_le_pow_right₀ (by decide) (expBound h))
    rw [pow_succ]
    omega
  have hp : 1 ≤ (2:ℕ)^(2^levelExp L) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [denominator,resolutionEq]
  refine le_trans ?_ (pow_le_pow_right₀ (by decide) hh)
  rw [pow_add]
  omega

def sufficient (L : ℕ) := 1 - 1/(denominator L : ℝ)

theorem enlarge {n d : ℕ} (hd : 2*n+2 ≤ d) (hf : StandardProblem.FixedResult (thresholdAt n)) :
    StandardProblem.FixedResult (1 - 1/(d:ℝ)) := by
  have hh : (2:ℝ)*n+2 ≤ d := by exact_mod_cast hd
  have h₁ : (0:ℝ) < 2*n+2 := by positivity
  have hs : thresholdAt n ≤ 1-1/(d:ℝ) := by
    rw [thresholdAt_one]
    exact sub_le_sub_left (one_div_le_one_div_of_le h₁ hh) 1
  exact ⟨hf.1.trans_le hs,sub_lt_self _ (one_div_pos.mpr (h₁.trans_le hh)),
    fun θ hl => hf.2.2 θ (hs.trans hl)⟩

theorem Front.sufficientLevel {j k J L : ℕ} (h : Front j k J L) :
    StandardProblem.FixedResult (sufficient L) :=
  enlarge (levelBound h.scale) h.resolves

#print axioms resolutionEq
#print axioms levelBound
#print axioms Front.sufficientLevel

end EHReflect.Resolution.Tower
