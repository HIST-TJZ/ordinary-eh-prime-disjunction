import EHReflect.TowerBox

/-! The first sieve width and its switch interval are powers of the carrier. -/
noncomputable section
namespace EHReflect.Resolution.Tower
open Path Arithmetic Limit Short

variable {z : ℕ} {ρ x : ℝ}

def bulk (z : ℕ) := z^2

theorem Box.base (h : Box z ρ) : (2:ℝ) ≤ z := h.rate.base
theorem Box.big (h : Box z ρ) : (1024:ℝ) ≤ z := by exact_mod_cast h.size
theorem Box.two (h : Box z ρ) : 2 ≤ z := by exact_mod_cast h.base
theorem Box.bulkGe (h : Box z ρ) : 2 ≤ bulk z :=
  h.two.trans (le_trans (pow_one z).symm.le (pow_le_pow_right₀
    (le_trans (by decide) h.two) (by decide : 1 ≤ 2)))

theorem Box.smallConst (h : Box z ρ) (hn : 0 ≤ x) (hu : x ≤ 1024) : Up z x 1 :=
  upConst h.base hn (hu.trans h.big)

theorem Box.upRad (h : Box z ρ) (n : ℕ) : Up z (rad (z^n)) (-n) := by
  rw [rad,one_div,Nat.cast_pow]
  exact ((downBase h.base).pow n).inv.raise (by omega)

theorem Box.downRad (h : Box z ρ) (n : ℕ) : Down z (rad (z^n)) (-n) := by
  rw [rad,one_div,Nat.cast_pow]
  have hp := basePos h.base
  exact (((upBase h.base).pow n).inv (by positivity)).lower (by omega)

theorem Box.upWidth (h : Box z ρ) : Up z (width (bulk z)) (-128) :=
  ((h.upRad 2).pow 64).raise (by decide)

theorem Box.downWidth (h : Box z ρ) : Down z (width (bulk z)) (-128) :=
  ((h.downRad 2).pow 64).lower (by decide)

theorem Box.upBand (h : Box z ρ) : Up z (band (bulk z)) (-100) :=
  ((h.upRad 2).pow 50).raise (by decide)

theorem Box.downBand (h : Box z ρ) : Down z (band (bulk z)) (-100) :=
  ((h.downRad 2).pow 50).lower (by decide)

theorem Box.downWindow (h : Box z ρ) :
    Down z (switchWindow (band (bulk z))) (-101) := by
  have hp := band_pos h.bulkGe
  have hu := (switchWindow_bounds hp (band_limit h.bulkGe)).2.1
  have hf : Down z (3/4) (-1) := by
    have hf' := (downOne h.base).div
      (h.smallConst (by norm_num : (0:ℝ) ≤ 4) (by norm_num)) (by norm_num)
    exact ⟨h.base,hf'.lo.trans (by norm_num)⟩
  exact ⟨h.base,(hf.mul h.downBand).lo.trans (by linarith only [hu])⟩

theorem Box.roughBand (h : Box z ρ) : 2*band (bulk z) ≤ ρ/400 := by
  have v := h.smallConst (by norm_num : (0:ℝ) ≤ 400) (by norm_num)
  have u := h.smallConst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  exact (u.mul h.upBand).le (h.rough.div v (by norm_num)) (by decide)

theorem Box.change (h : Box z ρ) : 50*changeWidth (bulk z)*(maxRank ρ:ℝ) ≤ 1 := by
  have v := h.smallConst (by norm_num : (0:ℝ) ≤ 50) (by norm_num)
  have u := h.smallConst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  exact ((v.mul (h.upWidth.add (u.mul h.upBand))).mul h.rank).leOne (by decide)

theorem Box.mass (h : Box z ρ) : evenCost numericRates.A ρ * rad (bulk z) ≤ room ρ :=
  (h.even.mul (h.upRad 2)).le h.space (by decide)

theorem Box.third (h : Box z ρ) : Up z (numericRates.thirdCost (bulk z)) 135 := by
  have v := h.smallConst (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have f := h.smallConst (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have c := h.smallConst (by norm_num : (0:ℝ) ≤ 64) (by norm_num)
  have u := (downOne h.base).div c (by norm_num)
  have w := (v.mul (h.square.div h.downWidth)).mul ((h.shield.div u).mul f)
  exact (w.add (upOne h.base)).raise (by decide)

#print axioms Box.downWindow
#print axioms Box.mass
#print axioms Box.third

end EHReflect.Resolution.Tower
