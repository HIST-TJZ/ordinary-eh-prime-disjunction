import EHReflect.ABudgetPositive898Forward
import EHReflect.ABudgetPositiveRank
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open EHReflect.Resolution.ABudgetNat (Together)
namespace EHReflect.Resolution.ABudgetPositive898
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open ABudgetRate15 (prices fixed_boards otherRows)
open Weighted Opposite Separate Leibniz
open ABudget (forwardBudget joinedPositiveExactRank forwardBudget_nn)
open ABudgetCalibration (shiftedBudget)
variable {v : Ultrafilter ℕ} {S : ℕ → ℕ} {s : Bool}
theorem rear9
    (hl : EHAt (level (posIndex 14))) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ), GoodBase (S i)) (s : Bool) :
    let T := reflectTables v S
    Fixed v (T.switched 16) (choice s) (choice (!s)) (width 9) (2*band 16)
        (T.mean 9) prices.A ∧
    ∀ᶠ i in (v : Filter ℕ), linked (T.forward s i) (T.switched 16 i) (choice s) (choice (!s))
      (width 9) (band 16) := by
  intro T
  have hz' : 2 ≤ 16 := by decide
  constructor
  · exact ABudgetRate15.width_terms (indexGe (by decide : 1 ≤ 14)) hl hS hX (.reverse s (band 16))
      ⟨band_pos hz',band_limit hz'⟩ (width_pos (by decide : 2 ≤ 9))
      (by change width 9+2*band 16 < 1/12;linarith only [width_tiny (by decide : 2 ≤ 9),band_tiny hz']) coarse9
  · exact Eventually.of_forall fun i =>
      (board (S i)).exact_link s _ (band_pos hz') (band_limit hz')

theorem moment9 {i : ℕ} (hg : Up 2 (i:ℝ) 46) :
    9*(i:ℝ)^2*(2^9)*(2^9+1+4*(46:ℝ))*shiftedBudget prices.A*(2+8*200)*((band 16)^2/width 9) +
    (256/253)*forwardBudget prices.A*width 9*(2+Real.log (1/width 9)) ≤ Four.dy 36 := by
  have hi : (i:ℝ) ≤ 2^46 := by simpa only [zpow_natCast] using hg.hi
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg i : (0:ℝ) ≤ i) hi 2
  let X : ℝ := 9*(2^9)*(2^9+1+4*(46:ℝ))*shiftedBudget prices.A*(2+8*200)*((band 16)^2/width 9)
  have hp := width_pos (by decide : 2≤9)
  have hc : 0 ≤ X := by
    have hA := prices.nn
    have hb : 0≤shiftedBudget prices.A := by unfold shiftedBudget; positivity
    unfold X
    positivity
  have h' : 9*(i:ℝ)^2*(2^9)*(2^9+1+4*(46:ℝ))*shiftedBudget prices.A*(2+8*200)*((band 16)^2/width 9) ≤
      9*((2:ℝ)^46)^2*(2^9)*(2^9+1+4*(46:ℝ))*shiftedBudget prices.A*(2+8*200)*((band 16)^2/width 9) := by
    calc
      _ = (i:ℝ)^2*X := by dsimp [X];ring
      _ ≤ ((2:ℝ)^46)^2*X := mul_le_mul_of_nonneg_right hs hc
      _ = _ := by dsimp [X];ring
  have hlog : Real.log (1/width 9) ≤ 512 := by
    rw [show (1/width 9:ℝ)=(9:ℝ)^64 by norm_num [Path.width,Path.rad],Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)]
  have hE := mul_le_mul_of_nonneg_left (add_le_add_left hlog 2)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤256/253) (forwardBudget_nn prices.nn)) (width_pos (by decide : 2≤9)).le)
  exact (add_le_add h' hE).trans (by norm_num [shiftedBudget,forwardBudget,ABudgetRate15.prices,ABudgetRate15.amount,Path.band,Path.width,Path.rad,Four.dy])

theorem both9
    (hl : EHAt (level (posIndex 14))) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ), GoodBase (S i))
    (he : Evidence v prices (rad (posIndex 14)) (reflectTables v S))
    (ho : Other v (reflectTables v S) prices (Weighted.sieve 520)) :
    Together v (reflectTables v S) 9 16 46 35 9 := by
  intro s
  have hm : 2≤9 := by decide
  have hz : 2≤16 := by decide
  obtain ⟨g,hg⟩ := front_exists he s hm coarse9
  have hp := he.rear s _ (at_step hz)
  obtain ⟨hh,hlink⟩ := rear9 hl hS hX s
  have hj : 0 < width 9+2*band 16 := by linarith [width_pos hm,band_pos hz]
  obtain ⟨c,hf,hc⟩ := fixed_density hj hh.main (choice_facing s) hp.pos hp.unit
    hp.ordered hh.upper hh.poly
  have hy := he.front s
  have hu : 50*(width 9+2*band 16)*Four.rankFactor 0 ≤ 1 := by
    norm_num [Four.rankFactor]
    linarith only [width_tiny hm,band_tiny hz]
  have hv : 50*width 9*Four.rankFactor 1 ≤ 1 := by
    norm_num [Four.rankFactor]
    linarith only [width_tiny hm]
  have hlink' := hg.family.link hf hy.unit hp.unit hy.pos (width_pos hm) hv (band_pos hz)
    (band_limit hz) hj hu hlink
  refine ⟨c,⟨_,hf⟩,hc.basic,?_⟩
  intro l ha hb hc' hn hr
  have hx := joinedPositiveExactRank (width_pos hm) ((width_tiny hm).trans (by norm_num)) (band_pos hz) (band_tiny hz)
    (by norm_num [Path.width,Path.band,Path.rad] : 4*width 9≤band 16)
    (by norm_num [Path.band,Path.rad] : 1≤2^200*band 16) prices.nn
    hg.done hlink' hc ha hb hc' hn hr
  have hforward := mul_le_mul_of_nonneg_left (forward9 hl hS hX he ho hg) (by norm_num : (0:ℝ)≤2)
  rw [← mul_div_assoc] at hforward
  exact hx.trans ((add_le_add (moment9 hn) hforward).trans_eq (by norm_num [Four.dy]))
#print axioms rear9
#print axioms moment9
#print axioms both9
end EHReflect.Resolution.ABudgetPositive898
