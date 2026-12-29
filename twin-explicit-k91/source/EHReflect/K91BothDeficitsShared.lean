import EHReflect.FrozenSlabShared
import EHReflect.K91ForwardDeficit
import EHReflect.K91ResidualCap
import EHReflect.K91RankPaidActual
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments
open Resolution.K91Hybrid

theorem costI91_eq : (Resolution.K91.IR184SharpSimple:ℝ)=54325*(3*rearDelta91) := by
  rw [rearDelta_cast91]
  unfold Resolution.K91.IR184SharpSimple Resolution.K91.hEffR184SharpSimple
  push_cast
  ring

theorem rearDelta_nn91 : 0≤rearDelta91 := by
  unfold rearDelta91
  exact add_nonneg rearD0_nn91 (mul_nonneg rearD1_nn91 (by norm_num))

theorem costI91_small : (Resolution.K91.IR184SharpSimple:ℝ)<41/1000 := by
  norm_num [Resolution.K91.IR184SharpSimple,Resolution.K91.hEffR184SharpSimple,Resolution.K91.A,
    Resolution.K91.s,Resolution.K91.cap,Resolution.K91.b,Resolution.K91.d]

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
theorem rear_deficit_actual91 (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) (s : Bool)
    (hBad : ∀ᶠ i in (u:Filter ι),Bad (S i))
    (hRef : Mask91.clippedRef tau qH ≤ (5/10^13)/b+32/10^11) :
    ∃ e, Ready u S (.reverse s d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) e ∧
      2*M u S coarse b-e [1]+(Resolution.K91.IR184SharpSimple:ℝ)<41/1000 := by
  obtain ⟨a,e,ha,he',hr,hl,h0⟩ := coarse_bad_linked he hS hX s hBad
  have hLJ := frozen_slab_both91 he hS hX s hBad
  have hL := hLJ.mono fun i hi=>hi.1
  have hJ := hLJ.mono fun i hi=>hi.2
  have hR := residual_cap91 he hS hX s hRef
  have hband := band_strict91 he hS hX s ha hr hL hJ hR
  exact ⟨e,he',deficit_strict91 ha.2.1 hl hband⟩

theorem both_deficit_actual91 (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i))
    (hBad : ∀ᶠ i in (u:Filter ι),Bad (S i))
    (hRef : Mask91.clippedRef tau qH ≤ (5/10^13)/b+32/10^11) :
    ∃ a0 a1 : Parts→ℝ, ∃ B : ℝ,
      Ready u S (.reverse false d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a0 ∧
      Ready u S (.reverse true d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a1 ∧
      0≤B ∧ 2*M u S coarse b-a0 [1]≤B ∧ 2*M u S coarse b-a1 [1]≤B ∧
      B+54325*(3*rearDelta91)<41/1000 := by
  obtain ⟨a0,h0,h0b⟩ := rear_deficit_actual91 he hS hX false hBad hRef
  obtain ⟨a1,h1,h1b⟩ := rear_deficit_actual91 he hS hX true hBad hRef
  let B : ℝ := max 0 (max (2*M u S coarse b-a0 [1]) (2*M u S coarse b-a1 [1]))
  refine ⟨a0,a1,B,h0,h1,le_max_left _ _,?_,?_,?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  rw [←costI91_eq]
  have hB : B < 41/1000-(Resolution.K91.IR184SharpSimple:ℝ) := by
    unfold B
    exact max_lt_iff.mpr ⟨sub_pos.mpr costI91_small,max_lt_iff.mpr ⟨(lt_sub_iff_add_lt).2 h0b,(lt_sub_iff_add_lt).2 h1b⟩⟩
  exact (lt_sub_iff_add_lt).1 hB
#print axioms rear_deficit_actual91
#print axioms both_deficit_actual91
end EHReflect.Arithmetic.Frozen91
