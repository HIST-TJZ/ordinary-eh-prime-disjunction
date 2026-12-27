import EHReflect.TiltHigh
import EHReflect.TiltLow

/-! Comparison of the synthetic and genuine parameters in base two. -/
noncomputable section
namespace EHReflect.Resolution.Tilt
open Filter Topology MeasureTheory Limit Four Arithmetic Path Finset Set Tower

variable {ρ x : ℝ} {L r i d : ℕ} {a : ℤ}

theorem highNumeric (h : Down 2 ρ (-L)) (hr : 9*L+6100 ≤ r) :
    priceHigh numericRates.A ρ r ≤ 1/16 := by
  have hb := h.div (up2 400 9 (by norm_num) (by norm_num)) (by norm_num)
  have hu := h.div (upBase le_rfl) (by norm_num)
  have hv := ((upOne (le_refl (2:ℝ))).div hu).pow 8
  have hc := (up2 8 3 (by norm_num) (by norm_num)).mul hv
  have hh : Up 2 (total numericRates.A ρ (ρ/400) 8) (9*(L:ℤ)+6080) := by
    unfold total
    rw [Nat.cast_ofNat]
    exact (((upA.div hb).mul hc).add (upOne le_rfl)).raise (by omega)
  exact (((upDy r).mul hh).raise (by omega : -(r:ℤ)+(9*L+6080) ≤ -4)).hi.trans (by norm_num)

theorem rankDy (i : ℕ) : maxRank (Four.dy i) = 2^(i+1) := by
  have e : 2/Four.dy i = ((2^(i+1):ℕ):ℝ) := by
    rw [Four.dy,one_div,inv_pow,div_inv_eq_mul,pow_succ']
    norm_cast
  rw [maxRank,e,Nat.ceil_natCast]

theorem windowDy (h : Down 2 ρ (-L)) (hs : ρ < 1)
    (hr : r ≤ 2^(i+1)) (hprod : (L+1)*r ≤ (i+1)*2^(i+1)) :
    Window ρ (Four.dy i) r := by
  have ht := (upDy i).div (downBase le_rfl)
  have hu := h.div (upBase le_rfl) (by norm_num)
  refine ⟨h.pos,hs,Four.dy_pos i,by rw [rankDy]; exact hr,?_⟩
  rw [rankDy]
  apply (ht.pow _).le (hu.pow _)
  have hm : ((L:ℤ)+1)*r ≤ ((i:ℤ)+1)*(↑((2:ℕ)^(i+1)):ℤ) := by exact_mod_cast hprod
  linarith only [hm]

theorem dyRoom (hs : 2*(i+1)*2^(i+1)+2*2^(i+1)+(i+1)+5 ≤ d) :
    Down 2 (room (Four.dy i)) (-(d:ℤ)) := by
  have h := downDy i
  have u := ((h.div (upBase le_rfl) (by norm_num)).pow (maxRank (Four.dy i))).pow 2
  have v := (u.mul (downEven h)).div (up2 4 2 (by norm_num) (by norm_num)) (by norm_num)
  apply v.lower
  rw [rankDy]
  have hh : (2:ℤ)*(i+1)*↑((2:ℕ)^(i+1))+2*↑((2:ℕ)^(i+1))+(i+1)+5 ≤ d := by
    exact_mod_cast hs
  norm_num only [Nat.cast_ofNat]
  linarith only [hh]

theorem natBase (hd : 10 ≤ d) : (2:ℝ) ≤ ((2^d:ℕ):ℝ) := by
  exact_mod_cast le_trans (by decide : 2 ≤ (2:ℕ)^10)
    (pow_le_pow_right₀ (by decide) hd)

theorem toPower (u : Up 2 x a) (hd : 10 ≤ d) (ha : a ≤ d) :
    Up (↑(2^d:ℕ)) x 1 := by
  apply upConst (natBase hd) u.nn
  rw [Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast]
  exact (u.raise ha).hi

theorem fromPower (u : Down 2 x a) (hd : 10 ≤ d) (ha : -(d:ℤ) ≤ a) :
    Down (↑(2^d:ℕ)) x (-1) := by
  refine ⟨natBase hd,?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,zpow_neg,zpow_one,← zpow_natCast,← zpow_neg]
  exact (u.lower ha).lo

#print axioms highNumeric
#print axioms windowDy
#print axioms dyRoom

end EHReflect.Resolution.Tilt
