import EHReflect.OccupiedSpend

/-! Realize the finite sum of rank tests in the same weak limit as the original reflected board. -/
noncomputable section
namespace EHReflect.Resolution.Occupied
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Lattice (tile tile_nn tile_pays row_cover under spend budget residual_event)
open Weighted Separate Coupling

variable {p m z I G q L r a b j : ℕ} {F : ℝ → ℝ} {c : Parts → ℝ}
    {β : Type*} {v : Ultrafilter ℕ} {T : Tables β} {s : Bool}

theorem Mesh.main_event (h : Mesh m z I G q L r a b j)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (hc : Core v T s m z G q a c) (hf : Grid.Slope F 8)
    (hF : Continuous (Grid.main (2^b) F)) :
    ∀ᶠ i in (v : Filter ℕ),
      (∑ n ∈ ranks r, (T.switched (2^z) i).eval
        (tile (choice s) (choice (!s)) (width (2^m)) L a n (Grid.main (2^b) F))) ≤
      Four.dy (L+31) := by
  have hp := he.rear s _ (at_step (pairGe h.window))
  have hlim : Tendsto (fun i => ∑ n ∈ ranks r, (T.switched (2^z) i).eval
        (tile (choice s) (choice (!s)) (width (2^m)) L a n (Grid.main (2^b) F)))
      v (𝓝 (∑ n ∈ ranks r, spend L a n (2^b) c F)) := by
    apply tendsto_finset_sum
    intro n hn
    have hn' := mem_range.mp (mem_filter.mp hn).1
    obtain ⟨B,hh⟩ := hc.family
    have h₁ : Four.rankFactor n ≤ (r:ℝ) := by
      rw [Four.rankFactor];exact_mod_cast (show n+1 ≤ r from hn')
    have h₂ := (mul_le_mul_of_nonneg_left h₁
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 50) (joint_pos h.bulk h.window).le)).trans
      (joint_rank h.ratio h.bits h.rankLimit)
    have ht := hh.exact hp.unit (joint_pos h.bulk h.window) h₂ _
      (Grid.test_cont hF (Speed.length L a))
    simpa only [tile,Row.smul,spend] using ht.const_mul (4/((n+1).factorial:ℝ))
  have hcost := (h.sum_cost hc hf hF).trans_lt (show Four.dy (L+32) < Four.dy (L+31) by
    rw [show L+32=L+31+1 by omega,Four.dy_succ,Four.low]
    linarith only [Four.dy_pos (L+31)])
  exact (hlim.eventually (gt_mem_nhds hcost)).mono fun _ hi => le_of_lt hi

#print axioms Mesh.main_event
end EHReflect.Resolution.Occupied
