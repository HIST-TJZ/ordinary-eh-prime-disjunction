import EHReflect.Room
import EHReflect.LargeDen

/-! Removing the integer rounding and replacing the totient denominator
at the cost of arbitrarily many logarithms. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

def normalVolume (X m : ℕ) := (X:ℝ)/m/3 * smallProduct X

theorem small_le {X : ℕ} (h : GoodBase (X)) : smallProduct X ≤ 1 :=
  prod_le_one (fun _ he => (risk_bound h (prime_below _ _ he)).1.le)
    fun _ he => sub_le_self _ (risk_nn _ (prime_below _ _ he))

theorem normalVolume_bounds {X : ℕ} (h : GoodBase (X)) (m : ℕ) :
    0 ≤ normalVolume X m ∧ normalVolume X m ≤ (X:ℝ)/m := by
  have hp := small_pos h
  unfold normalVolume
  exact ⟨by positivity,(mul_le_of_le_one_right (by positivity) (small_le h)).trans
    (div_le_self (by positivity) (by norm_num))⟩

namespace Mode

variable {X m : ℕ} {o : Mode} {S : Finset ℕ}

theorem Location.volume_diff (h : o.Location X m) : |o.volume X m - X/m/3| ≤ 1 := by
  have hm : (0:ℝ)<m := by exact_mod_cast h.pos
  apply le_of_mul_le_mul_left _ hm
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm,mul_one,mul_sub,← mul_div_assoc,
    mul_div_cancel₀ _ hm.ne']
  exact h.volume_bounds

theorem Sift.pre_size (h : o.Sift X m) : 1 ≤ (X:ℝ)/m * (1/pre X) := by
  rw [mul_one_div,one_le_div (show (0:ℝ) < pre X by exact_mod_cast pre_pos X)]
  exact (show (pre X:ℝ) ≤ o.rightEnd X m by
    exact_mod_cast h.long.trans h.toLocation.end_bounds.2.1).trans h.toLocation.size

theorem Band.flatten_den (h : o.Band X m) (hs : S ⊆ eligible X m)
    (hx : Short.val S ≤ X) :
    |o.volume X m / tot S * smallProduct X - normalVolume X m * (1/Short.val S)| ≤
    X/m * logOne X * (1/pre X) * (1/tot S) := by
  have hh := primes_mono (eligible_primes _ _) hs
  have ha := (normalVolume_bounds h.multi m)
  have hp := tot_pos hh
  have hc := small_pos h.multi
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (abs_nonneg (o.volume X m - X/m/3)) (small_le h.multi) |>.trans
    (h.toLocation.volume_diff.trans h.toSift.pre_size)) (one_div_pos.mpr hp).le
  have hl := h.window.log_pos
  have h₂ := mul_le_mul (h.window.large_den (hs.trans (filter_subset _ _)) hx) ha.2 ha.1
    (by positivity)
  have he : o.volume X m / tot S * smallProduct X - normalVolume X m * (1/Short.val S) =
      (o.volume X m - X/m/3)*smallProduct X*(1/tot S) +
      (1/tot S - 1/(Short.val S:ℝ))*normalVolume X m := by
    unfold normalVolume
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hc,abs_of_pos (one_div_pos.mpr hp),
    abs_of_nonneg ha.1]
  unfold logOne
  linarith only [h₁,h₂]

#print axioms Band.flatten_den
end Mode
end EHReflect.Arithmetic
