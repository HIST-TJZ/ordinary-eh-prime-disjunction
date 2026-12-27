import EHReflect.K497SplitRatePowers
import EHReflect.ShortExchange

/-! The rank and mean bounds use the same uniform guard. The width remains fixed throughout the limit. -/
noncomputable section
namespace EHReflect.Resolution.K497Integration.Rate

open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Moments SizedLimit Leibniz
open ABudgetRate15Base (fraction part_pos part_paid curvature reverse_low)
open Path

def prices_split : Rates where
  A := amount_split
  nn := by unfold amount_split; positivity
  thirdCost := newRates.thirdCost
  pairCost := newRates.pairCost

theorem allowed_split : 4*((101:ℝ)/50)^2 ≤ amount_split := by norm_num [amount_split]

variable {n : ℕ} {u : Ultrafilter ℕ} {S : ℕ → ℕ}

theorem average_split (hS : Tendsto S u atTop) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    0 ≤ common u S b ∧ common u S b ≤ amount_split/b := by
  obtain ⟨_,_,hm⟩ := common_limit u S hS
  have he := (hm b hb hb').2
  refine ⟨(hm b hb hb').1.1,le_of_tendsto he ?_⟩
  filter_upwards [hS.eventually Sharp.guardEventually,hS.eventually (sized_eventual hb hb')]
    with i hg hs
  rw [← shield_norm]
  exact (hg.bound hs).2.trans (div_le_div_of_nonneg_right (by norm_num [amount_split]) hb.le)

theorem width_terms_split (cert : EnergyCertificate_split) (hn : 64 ≤ n) (he : EHAt (level n)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i)) (o : Mode) (ho : o.Allowed)
    {b : ℝ} (hb : 0 < b) (hl : b+o.loss < 1/12) (hd : rad n ≤ b) :
    Fixed u (fun i => o.row (board (S i))) o.a o.c b o.loss
      (common u S b) prices_split.A := by
  have hb' : b ≤ 1 := by linarith only [hl,ho.loss_nonneg]
  have hh := supported hn he (hd.trans (le_add_of_nonneg_right ho.loss_nonneg))
  exact ⟨average_split hS hb hb',
    SizedLimit.rank_upper_at_level hh ho Sharp.guardEventually hS hX hb hb' allowed_split,
    powers_split cert hh hS hX ho hb hl⟩


#print axioms allowed_split
#print axioms average_split
#print axioms width_terms_split

end EHReflect.Resolution.K497Integration.Rate
