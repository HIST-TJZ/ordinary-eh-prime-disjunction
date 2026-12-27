import EHReflect.ABudgetPositive898Pay
import EHReflect.ThinCosts
noncomputable section
open EHReflect.Resolution.ABudgetHeteroShort (fourth reserve oddPriceNet movingExact real_ranks)
namespace EHReflect.Resolution.ABudgetPositive898
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open ABudgetRate15 (prices fixed_boards otherRows)
open Weighted Opposite Separate Leibniz
open Thin (threshold minimum_scope)
theorem high_total15 (u : ℕ) :
    Up 2 (Tilt.total prices.A (Four.dy u) (Weighted.sieve u) 32) (62+33*(u:ℤ)) := by
  have ha := rate.div (sieveLo u)
  have hd := (downDy u).div (up2 2 1 (by norm_num) (by norm_num)) (by norm_num)
  have hv := up2 (32:ℕ) 5 (by norm_num) (by norm_num)
  exact ((ha.mul (hv.mul (((upOne le_rfl).div hd).pow 32))).add (upOne le_rfl)).raise
    (by norm_num only [Nat.cast_ofNat];omega)
theorem tail_paid15 {u : ℕ} (hu : u≤990) :
    Four.dy ABudgetHeteroShort.cutoff * Tilt.total prices.A (Four.dy u) (Weighted.sieve u) 32 ≤ 1 := by
  exact ((upDy ABudgetHeteroShort.cutoff).mul (high_total15 u)).leOne (by unfold ABudgetHeteroShort.cutoff;omega)
variable {v : Ultrafilter ℕ} {S : ℕ → ℕ} {s : Bool} {g : Parts → ℝ}
theorem coarse9 : rad (posIndex 14) ≤ width 9 := by
  rw [indexWidth]
  exact (Weighted.wide 14).le width9 (by decide)
theorem relative9 : width 9 ≤ band 16 := by norm_num [Path.width,Path.band,Path.rad]
theorem sieve520 : rad (posIndex 14) ≤ Weighted.sieve 520 := by
  rw [indexWidth]
  exact (Weighted.wide 14).le (sieveLo 520) (by decide)
theorem forward9
    (hl : EHAt (level (posIndex 14))) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ), GoodBase (S i))
    (he : Evidence v prices (rad (posIndex 14)) (reflectTables v S))
    (ho : Other v (reflectTables v S) prices (Weighted.sieve 520))
    (hg : FrontData v (reflectTables v S) prices s 9 g) :
    (∫ x, g x ∂simplex 2 1) / switchWindow (band 16) ≤ Four.dy 37 := by
  have hm : 2 ≤ 9 := by decide
  have hp := pairGe (by decide : 1 ≤ 14)
  have hz : 2 ≤ 16 := by decide
  have hj := (switchWindow_bounds (band_pos hz) (band_limit hz)).1
  refine (div_le_iff₀ hj).mpr (le_trans ?_ payment9)
  refine ABudgetHeteroShort.movingExact he ho hm hp (indexWidth 14).le
    (Four.dy_pos 520) ((upDy 520).le ((downOne le_rfl).div (up2 64 6 (by norm_num) (by norm_num)) (by norm_num)) (by decide))
    ?_ ?_ (sieveLo 520).pos ?_ (by positivity)
    (Four.dy_pos 520) ?_ ?_ ?_ ?_ (tail_paid15 (by decide)) hg
  · exact (Weighted.wide 14).le (downDy 520) (by decide)
  · exact (upDy 520).le width9 (by decide)
  · exact div_le_div_of_nonneg_left (Four.dy_pos 520).le (by norm_num) (by norm_num)
  · exact pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by decide)
  · unfold Weighted.sieve
    linarith only [Four.dy_pos 520]
  · have hd := coarse9.trans ((width_tiny hm).trans (by norm_num : (1:ℝ)/256 ≤ 1/64))
    exact Quadratic.wide_charge planCosts (supported (indexGe (by decide : 1 ≤ 14)) hl hd) hS hX s (at_step hm)
      (Four.dy_pos 520) ((upDy 520).le ((downOne le_rfl).div (up2 64 6 (by norm_num) (by norm_num)) (by norm_num)) (by decide))
  · exact real_ranks (supported (indexGe (by decide : 1 ≤ 14)) hl (show rad (posIndex 14)≤ABudgetHeteroShort.scope by rw [indexWidth]; exact (Weighted.wide 14).le (downDy 21) (by decide))) hS hX
      (by decide) (threshold 520) ((sieveHi 520).leOne (by decide)) s
#print axioms forward9
end EHReflect.Resolution.ABudgetPositive898
