import EHReflect.RadiusSpend

/-! The weak limit is tested against a fixed continuous reciprocal cutoff at each selected rank. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate Coupling

variable {p m z I G q L r a j : ℕ} {F : ℝ → ℝ} {c : Parts → ℝ}
    {β : Type*} {v : Ultrafilter ℕ} {T : Tables β} {s : Bool}

theorem Mesh.main_event (h : Mesh m z I G q L r a j)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (hc : Core v T s m z G q a c) (hf : Grid.Slope F 8) (hb : Bend F 8192)
    (hF : Continuous (Grid.main (2^L) F)) :
    ∀ᶠ i in (v : Filter ℕ),
      (∑ n ∈ ranks r, (T.switched (2^z) i).eval
        (tile (choice s) (choice (!s)) (width (2^m)) L a n (2^L) (Grid.main (2^L) F))) ≤
      Four.dy 40 := by
  have hp := he.rear s _ (at_step (pairGe h.window))
  have hlim : Tendsto (fun i => ∑ n ∈ ranks r, (T.switched (2^z) i).eval
        (tile (choice s) (choice (!s)) (width (2^m)) L a n (2^L) (Grid.main (2^L) F)))
      v (𝓝 (∑ n ∈ ranks r, spend L a n (2^L) c F)) := by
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
      ((Grid.test_cont hF (Speed.length L a)).mul (rad_cont (show 0 < (2:ℕ)^L by positivity)))
    simpa only [tile,Row.smul,spend] using ht.const_mul (4/((n+1).factorial:ℝ))
  have hcost := (h.sum_cost hc hf hb hF).trans_lt (show Four.dy 41 < Four.dy 40 by
    norm_num [Four.dy])
  exact (hlim.eventually (gt_mem_nhds hcost)).mono fun _ hi => le_of_lt hi

#print axioms Mesh.main_event

end EHReflect.Resolution.Radius
