import EHReflect.Band
import EHReflect.LogLevel

/-! One level for every allowed multiplier, both endpoints, and every
support with positive fixed slack. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset Filter Topology

structure Room (o : Mode) (X m : ℕ) (δ : ℝ) : Prop extends Band o X m where
  positive : 0 < δ
  spare : Real.log (pre X)*layers X + Real.log 4 ≤ δ/2 * Real.log X

variable {o : Mode} {X m q Y : ℕ} {δ : ℝ}

theorem Allowed.room (h : o.Allowed) (hd : 0 < δ) :
    ∀ᶠ X in atTop, GoodBase (X) → ∀ m ∈ o.multipliers X, o.Room X m δ := by
  have hh : Tendsto (fun X : ℕ =>
      (Real.log (pre X)*layers X+Real.log 4)/Real.log X) atTop (𝓝 0) := by
    simp_rw [add_div]
    simpa only [add_zero] using budget_scale.add
      ((tendsto_const_nhds (x:=Real.log 4)).div_atTop log_top)
  filter_upwards [h.band,hh.eventually (gt_mem_nhds (half_pos hd))] with X ha hb
  intro hX m hm
  have he := ha hX m hm
  exact ⟨he,hd,((div_lt_iff₀ he.logpos).mp hb).le⟩

theorem Room.paid (h : o.Room X m δ) (hq : 0 < q)
    (hl : Real.log q ≤ (1-o.loss-δ) * Real.log X) :
    o.level X m (stride δ) q := by
  intro S hs
  have hv := val_pos (primes_mono (prime_below _) (deck_mem.mp hs).1)
  have h₁ := h.toLocation.log_lower h.mark_mem h.logpos
  have he : Real.log (q * Short.val S : ℕ) + δ/2 * Real.log X ≤ Real.log (o.leftEnd X m) := by
    rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hq.ne') (by exact_mod_cast hv.ne')]
    linarith only [hl,h₁,h.spare,layer_size hs]
  have hb (Y : ℕ) (hy : o.leftEnd X m ≤ Y) (hy' : Y ≤ X) :
      q * Short.val S ∈ moduli Y (stride δ) := by
    have h₀ := h.toLocation.left_pos.trans_le hy
    apply log_moduli h₀ (Nat.mul_pos hq hv) (stride_ge _)
    have hr : Real.log (o.leftEnd X m) ≤ Real.log Y :=
      Real.log_le_log (by exact_mod_cast h.toLocation.left_pos) (by exact_mod_cast hy)
    have hj : Real.log Y ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast h₀) (by exact_mod_cast hy')
    have ha := mul_le_mul_of_nonneg_left (he.trans hr) (Nat.cast_nonneg (α:=ℝ) (stride δ))
    linarith only [ha,hj,mul_le_mul_of_nonneg_right (stride_margin h.positive) h.logpos.le]
  have ht := h.toLocation.end_bounds.2.1
  exact ⟨hb _ le_rfl (ht.trans h.toLocation.upper),hb _ ht h.toLocation.upper⟩

theorem Room.blocks (h : o.Room X m δ) {α : Type*} {I : Finset α} {U V : α → Finset ℕ}
    {j : ℕ} (hu : ∀ i ∈ I, U i ∪ V i ⊆ eligible X m)
    (hd : ∀ i ∈ I, Disjoint (U i) (V i))
    (hf : Fibre I (fun i => Short.val (U i ∪ V i)) j)
    (hl : ∀ i ∈ I, Real.log (Short.val (U i ∪ V i)) ≤ (1-o.loss-δ) * Real.log X) :
    ∑ i ∈ I, |o.screened X m (U i) (V i) - o.volume X m / tot (U i ∪ V i) *
        smallProduct X| ≤ bandCost (stride δ) j X * (X/m) :=
  (h.toSift.blocks h.multi h.window hu hd hf (fun i hi =>
    h.paid (val_pos (primes_mono (eligible_primes _ _) (hu i hi))) (hl i hi))).trans
    (h.toBand.block_le _ _)

theorem ordinary_band (he : OrdinaryEH) (δ : ℝ) (j : ℕ) :
    Rapid (bandCost (stride δ) j) := bandCost_rapid (he _ (stride_ge _)) j

#print axioms Room.paid
#print axioms Room.blocks
#print axioms ordinary_band
end EHReflect.Arithmetic.Mode
