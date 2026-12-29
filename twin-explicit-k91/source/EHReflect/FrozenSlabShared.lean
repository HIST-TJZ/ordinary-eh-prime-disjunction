import EHReflect.FrozenLinks91
import EHReflect.K91SlabFinalShared
import EHReflect.K91ThirdRankGuard
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Finset Limit Moments MeasureTheory Filter Topology
open Resolution.K91Hybrid
open Resolution.K91 (slabN slabThirdRankGuard slab_active_cap delta LUpper JUpper t tau)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000

/-- True frozen ordinary-EH slab bounds, not a Family or mixed-defect premise.
    Both marks refer to the same actual fine Bad density. -/
theorem frozen_slab_both91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i))
    (s : Bool) (hBad : ∀ᶠ i in (u : Filter ι),Bad (S i)) :
    ∀ᶠ i in (u : Filter ι),
      ((board (S i)).front s).eval ((orientedActive d (Resolution.K91.t:ℝ) (Resolution.K91.tau:ℝ)).indicator
        (marked first last f 2 (fun _=>1))) ≤ (LUpper:ℝ) ∧
      ((board (S i)).front s).eval ((orientedActive d (Resolution.K91.t:ℝ) (Resolution.K91.tau:ℝ)).indicator
        (marked first last f 2 List.prod)) ≤ (JUpper:ℝ) := by
  obtain ⟨a,ha,ha0⟩ := fine_bad he hS hX s hBad
  have hB : Basic u (fun i=>(board (S i)).front s) first last :=
    Board.front_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s
  have hFa : Family u (Lower91.samplesGeneric (fun i=>(board (S i)).front s)
      first last fine f f) ((27/2)/f) a := by
    simpa [Mode.row,Mode.a,Mode.c,Mode.loss] using ha.1
  have hδ : ∀ j<52,
      (∀ k i : ℕ, i≤k → k<slabN j+5 → ∀ᵐ t ∂simplex k 1,
        |defect i (error (error (signed (M u S fine f) a))) t|≤(delta:ℝ)) ∧
      (∀ k i : ℕ, 1 ≤ i → i≤k → k<slabN j+5 → ∀ᵐ t ∂simplex k 1,
        |defect i (Moments.side (error (signed (M u S fine f) a))) t|≤(delta:ℝ)) := by
    intro j hj
    have hg := slabThirdRankGuard j hj
    apply fine_mixed_third91 he hS hX s ha (slabN j+5)
    push_cast
    convert hg using 1 <;> ring
  have h1 : ∀ j<52, ∀ k i : ℕ, i≤k → k+1≤slabN j+5 → ∀ᵐ t ∂simplex k 1,
      |defect i (error (error (signed (M u S fine f) a))) t|≤(delta:ℝ) := by
    intro j hj k i hi hk
    exact (hδ j hj).1 k i hi (by omega)
  have h2 : ∀ j<52, ∀ k i : ℕ, 1 ≤ i → i≤k → k+1≤slabN j+5 → ∀ᵐ t ∂simplex k 1,
      |defect i (Moments.side (error (signed (M u S fine f) a))) t|≤(delta:ℝ) := by
    intro j hj k i h0 hi hk
    exact (hδ j hj).2 k i h0 hi (by omega)
  have hf0 : 0<f := by norm_num [f,Resolution.K91.f]
  have hrank : 50*f*Four.rankFactor 2≤1 := by norm_num [f,Resolution.K91.f,Four.rankFactor]
  have hl := slab_active_cap hFa hB.pos hB.unit hB.ordered hf0 hrank
    ha.2.1.basic ha.2.1.symm (M u S fine f) h1 h2 ha0 1 (Or.inl rfl)
  have hj := slab_active_cap hFa hB.pos hB.unit hB.ordered hf0 hrank
    ha.2.1.basic ha.2.1.symm (M u S fine f) h1 h2 ha0 2 (Or.inr rfl)
  filter_upwards [hl,hj] with i hi hj
  exact ⟨by simpa only [if_pos rfl] using hi,by simpa only [if_neg (by decide : (2:ℕ)≠1)] using hj⟩

#print axioms frozen_slab_both91
end EHReflect.Arithmetic.Frozen91
