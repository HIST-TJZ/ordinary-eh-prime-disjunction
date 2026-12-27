import EHReflect.MixedBandCost
import EHReflect.FiniteCharges

/-! The normalized tail is geometrically small uniformly in all
sufficiently small fixed switching widths. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Four Filter Topology

variable {o : Mode} {X : ℕ} {B D C w v r : ℝ} {F G : ℝ → ℝ}

theorem PairRoom.eventual (he : OrdinaryEH) (ho : o.Allowed) (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ X in atTop, GoodBase (X) → PairRoom o X r := by
  filter_upwards [ho.stage hr,room_eventual hr hr',
    (ho.ratio_limit he).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    (Test.totalRapid he r 0).to_zero.eventually (gt_mem_nhds zero_lt_one)]
      with X hs hb ht hy hX
  exact ⟨hs hX,hb,ht.le,hy.le⟩

theorem PairRoom.pair_le (h : PairRoom o X r) (hC : ShieldBound C)
    (hf : ShortProfile B 1 w F) (hg : ShortProfile D 1 v G)
    (hp : 2*w+3*r ≤ 1-o.loss-r) (hq : 2*v+3*r ≤ 1-o.loss-r) (i j : ℕ) :
    o.count (board X) (pairedBand X r F G i j) ≤ pairBudget B C r + pairBudget D C r := by
  have he : pairedBand X r F G i j = fun Y Z =>
      (dy j)^2 * pairHalf X r F i j true Y Z +
      (dy i)^2 * pairHalf X r G j i false Y Z := rfl
  rw [he,Mode.count_add,Mode.count_mul,Mode.count_mul]
  exact add_le_add (h.income hC hf hp i j true) (h.income hC hg hq j i false)

theorem PairRoom.total (h : PairRoom o X r) (hC : ShieldBound C)
    (hf : ShortProfile B 1 w F) (hg : ShortProfile D 1 v G)
    (hp : 2*w+3*r ≤ 1-o.loss-r) (hq : 2*v+3*r ≤ 1-o.loss-r) (J : ℕ) :
    o.count (board X) (pairTail X (bandTop r J/4) F G) ≤
      8 * dy J * (pairBudget B C r + pairBudget D C r) := by
  obtain ⟨N,hn⟩ := h.bands.cover
  let A := fun z : ℕ × ℕ => fun Y Z =>
    dy z.1 * dy z.2 * pairedBand X r F G z.1 z.2 Y Z
  have ht : o.count (board X) (pairTail X (bandTop r J/4) F G) ≤
      o.count (board X) (fun Y Z => ∑ z ∈ fringe J N, A z Y Z) :=
    h.stage.allowed.count_mono fun _ _ hY hZ =>
      point_fringe h.bands hn hY.residual hZ.residual F G J
  rw [Mode.count_sum] at ht
  apply ht.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fringe_le J N)
    (add_nonneg (pairBudget_nn B hC h.bands.pos) (pairBudget_nn D hC h.bands.pos)))
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  unfold A
  rw [Mode.count_mul]
  exact mul_le_mul_of_nonneg_left (h.pair_le hC hf hg hp hq _ _)
    (mul_nonneg (dy_pos _).le (dy_pos _).le)

#print axioms PairRoom.total
end EHReflect.Arithmetic
