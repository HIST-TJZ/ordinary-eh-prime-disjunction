import EHReflect.TowerFront

/-! A lower bound for the entire rank allowance. It includes the loss from every row and both orientations. -/
noncomputable section
namespace EHReflect.Resolution.Tower
open Path Arithmetic Limit Short

variable {ρ : ℝ} {L : ℕ}

def depth (L : ℕ) : ℕ := 64*L*2^L
def carrier (L : ℕ) : ℕ := 2^depth L

theorem rankLe (h : Down 2 ρ (-L)) : maxRank ρ ≤ 2^(L+1) := by
  apply Nat.ceil_le.mpr
  push_cast
  have hu := ((upBase (le_refl (2:ℝ))).div h).raise
    (by omega : 1 - (-(L:ℤ)) ≤ ((L+1:ℕ):ℤ))
  simpa only [zpow_natCast] using hu.hi

theorem upRank (h : Down 2 ρ (-L)) : Up 2 (maxRank ρ : ℝ) (L+1) := by
  have e : (maxRank ρ:ℝ) ≤ (2:ℝ)^(L+1) := by exact_mod_cast rankLe h
  exact (up2 _ (L+1) (by positivity) e).raise (by omega)

theorem upRankDen (h : Down 2 ρ (-L)) :
    Up 2 (8*maxMixed ρ*(maxRank ρ:ℝ)) (3+2*maxRank ρ+(L+1)) := by
  have u := up2Pow (maxRank ρ)
  exact (((up2 8 3 (by norm_num) (by norm_num)).mul (u.mul u)).mul (upRank h)).raise (by omega)

theorem downEven (h : Down 2 ρ (-L)) :
    Down 2 (evenBudget ρ) (-(3+2*(maxRank ρ:ℤ)+(L+1))) := by
  have hd := maxRank_pos h.pos
  exact (upRankDen h).inv (by unfold maxMixed; positivity)

theorem depthGe (L : ℕ) : 64*L ≤ depth L := by
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem rankDepth {D : ℕ} (hL : 6050 ≤ L) (hD : D ≤ 2^(L+1)) :
    -(depth L:ℤ) ≤ (-(L:ℤ)-1)*D*2 + (-(3+2*(D:ℤ)+(L+1))) - 2 := by
  have h₂ : D ≤ 2^L*2 := by simpa only [pow_succ] using hD
  have ha : (1:ℤ) ≤ L := by omega
  have hb : (1:ℤ) ≤ (↑(2^L:ℕ):ℤ) := by
    exact_mod_cast (show 1 ≤ (2:ℕ)^L from Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hc : (D:ℤ) ≤ (↑(2^L:ℕ):ℤ)*2 := by exact_mod_cast h₂
  have hd := mul_le_mul_of_nonneg_left hc (show (0:ℤ) ≤ L by omega)
  have he := mul_le_mul_of_nonneg_left hb (show (0:ℤ) ≤ L by omega)
  have hf := mul_le_mul_of_nonneg_right ha (show (0:ℤ) ≤ (↑(2^L:ℕ):ℤ) by omega)
  rw [depth,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hd,he,hf,ha,hc]

theorem downRoom (hL : 6050 ≤ L) (h : Down 2 ρ (-L)) :
    Down 2 (room ρ) (-(depth L:ℤ)) := by
  have u := ((h.div (upBase le_rfl) (by norm_num)).pow (maxRank ρ)).pow 2
  have v := (u.mul (downEven h)).div (up2 4 2 (by norm_num) (by norm_num)) (by norm_num)
  exact v.lower (rankDepth hL (rankLe h))

#print axioms rankLe
#print axioms downRoom

end EHReflect.Resolution.Tower
