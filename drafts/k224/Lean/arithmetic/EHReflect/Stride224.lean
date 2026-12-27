import EHReflect.OneLevel
import EHReflect.Room

/-! Exact smaller arithmetic reserve, with all physical loss still paid.
This module does not redefine the verified original stride or Room. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

def stride224 (δ : ℝ) : ℕ := ⌈(1001:ℝ)/(1000*δ)⌉₊+2

theorem stride224_ge (δ : ℝ) : 2 ≤ stride224 δ := by unfold stride224; omega

theorem stride224_margin {δ : ℝ} (hd : 0 < δ) :
    1 ≤ (stride224 δ:ℝ)*(1000*δ/1001) := by
  have hp : 0 < 1000*δ/1001 := by positivity
  rw [← div_le_iff₀ hp]
  have he : 1/(1000*δ/1001) = (1001:ℝ)/(1000*δ) := by field_simp
  rw [he]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (show ⌈(1001:ℝ)/(1000*δ)⌉₊ ≤ stride224 δ by unfold stride224; omega))

def fine224 (n : ℕ) : ℝ := (1001:ℝ)/(1000*(n:ℝ))

theorem fine224_pos {n : ℕ} (hn : 0 < n) : 0 < fine224 n := by unfold fine224; positivity

theorem stride224_le {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : fine224 n ≤ δ) :
    stride224 δ ≤ n+2 := by
  have hδ := (fine224_pos hn).trans_le hd
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  apply Nat.add_le_add_right
  apply Nat.ceil_le.mpr
  have h1 := (div_le_iff₀ (show 0 < 1000*(n:ℝ) by positivity)).mp hd
  change (1001:ℝ)/(1000*δ) ≤ n
  apply (div_le_iff₀ (show 0 < 1000*δ by positivity)).mpr
  nlinarith only [h1]

theorem supported224 {n K : ℕ} (hn : 0 < n) (hK : n+2 ≤ K)
    (he : EHAt K) {δ : ℝ} (hd : fine224 n ≤ δ) : EHAt (stride224 δ) :=
  he.weaken (stride224_ge δ) ((stride224_le hn hd).trans hK)

theorem frozen224 {δ : ℝ} (he : EHAt (2^224))
    (hd : fine224 (2^224-3) ≤ δ) : EHAt (stride224 δ) := by
  exact supported224 (by decide : 0 < (2^224-3:ℕ)) (by decide : (2^224-3:ℕ)+2 ≤ 2^224) he hd

#print axioms stride224_margin
#print axioms stride224_le
#print axioms frozen224
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic.Mode
open Short Finset Filter Topology

structure Room224 (o : Mode) (X m : ℕ) (δ : ℝ) : Prop extends Band o X m where
  positive : 0 < δ
  spare : Real.log (pre X)*layers X + Real.log 4 ≤ δ/1001 * Real.log X

variable {o : Mode} {X m q Y : ℕ} {δ : ℝ}

theorem Allowed.room224 (h : o.Allowed) (hd : 0 < δ) :
    ∀ᶠ X in atTop, GoodBase X → ∀ m ∈ o.multipliers X, o.Room224 X m δ := by
  have hh : Tendsto (fun X : ℕ =>
      (Real.log (pre X)*layers X+Real.log 4)/Real.log X) atTop (𝓝 0) := by
    simp_rw [add_div]
    simpa only [add_zero] using budget_scale.add
      ((tendsto_const_nhds (x:=Real.log 4)).div_atTop log_top)
  filter_upwards [h.band,hh.eventually (gt_mem_nhds (show 0 < δ/1001 by positivity))] with X ha hb
  intro hX m hm
  have he := ha hX m hm
  exact ⟨he,hd,((div_lt_iff₀ he.logpos).mp hb).le⟩

theorem Room224.toRoom (h : o.Room224 X m δ) : o.Room X m δ := by
  refine ⟨h.toBand,h.positive,h.spare.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ h.logpos.le
  linarith only [h.positive]

theorem Room224.paid (h : o.Room224 X m δ) (hq : 0 < q)
    (hl : Real.log q ≤ (1-o.loss-δ) * Real.log X) :
    o.level X m (stride224 δ) q := by
  intro S hs
  have hv := val_pos (primes_mono (prime_below _) (deck_mem.mp hs).1)
  have h₁ := h.toLocation.log_lower h.mark_mem h.logpos
  have he : Real.log (q * Short.val S : ℕ) + (1000*δ/1001) * Real.log X ≤ Real.log (o.leftEnd X m) := by
    rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hq.ne') (by exact_mod_cast hv.ne')]
    linarith only [hl,h₁,h.spare,layer_size hs]
  have hb (Y : ℕ) (hy : o.leftEnd X m ≤ Y) (hy' : Y ≤ X) :
      q * Short.val S ∈ moduli Y (stride224 δ) := by
    have h₀ := h.toLocation.left_pos.trans_le hy
    apply log_moduli h₀ (Nat.mul_pos hq hv) (stride224_ge _)
    have hr : Real.log (o.leftEnd X m) ≤ Real.log Y :=
      Real.log_le_log (by exact_mod_cast h.toLocation.left_pos) (by exact_mod_cast hy)
    have hj : Real.log Y ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast h₀) (by exact_mod_cast hy')
    have ha := mul_le_mul_of_nonneg_left (he.trans hr) (Nat.cast_nonneg (α:=ℝ) (stride224 δ))
    linarith only [ha,hj,mul_le_mul_of_nonneg_right (stride224_margin h.positive) h.logpos.le]
  have ht := h.toLocation.end_bounds.2.1
  exact ⟨hb _ le_rfl (ht.trans h.toLocation.upper),hb _ ht h.toLocation.upper⟩

theorem Room224.blocks (h : o.Room224 X m δ) {α : Type*} {I : Finset α} {U V : α → Finset ℕ}
    {j : ℕ} (hu : ∀ i ∈ I, U i ∪ V i ⊆ eligible X m)
    (hd : ∀ i ∈ I, Disjoint (U i) (V i))
    (hf : Fibre I (fun i => Short.val (U i ∪ V i)) j)
    (hl : ∀ i ∈ I, Real.log (Short.val (U i ∪ V i)) ≤ (1-o.loss-δ) * Real.log X) :
    ∑ i ∈ I, |o.screened X m (U i) (V i) - o.volume X m / tot (U i ∪ V i) *
        smallProduct X| ≤ bandCost (stride224 δ) j X * (X/m) :=
  (h.toSift.blocks h.multi h.window hu hd hf (fun i hi =>
    h.paid (val_pos (primes_mono (eligible_primes _ _) (hu i hi))) (hl i hi))).trans
    (h.toBand.block_le _ _)

theorem ordinary_band224_at_level (he : EHAt (stride224 δ)) (j : ℕ) :
    Rapid (bandCost (stride224 δ) j) := bandCost_rapid he j

#print axioms Allowed.room224
#print axioms Room224.paid
#print axioms Room224.blocks
#print axioms ordinary_band224_at_level
end EHReflect.Arithmetic.Mode
