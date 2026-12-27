import EHReflect.FinitePair

/-! Contradiction directly from the finite switched rows. -/
noncomputable section
namespace EHReflect.Limit
open Set MeasureTheory Filter Topology Four

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair}

def noAtoms (w : Pair) := ¬ ((first w).length = 1 ∧ (last w).length = 1)

theorem noAtoms_closed : IsClosed {w | noAtoms w} :=
  (((isOpen_discrete ({1} : Set ℕ)).preimage (parts_length.comp fst_cont)).inter
   ((isOpen_discrete ({1} : Set ℕ)).preimage (parts_length.comp snd_cont))).isClosed_compl

theorem finite_contradiction {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (hn : ∀ᶠ i in (u : Filter ι), Holds (R i) noAtoms)
    (h₁ : unitRows u R first) (h₂ : unitRows u R last)
    (ha : OpenRows u R first last P) (hc : OpenRows u R last first P)
    (he : evenRows u R first) (he' : evenRows u R last)
    (ht : ∀ j k, smallRows u R (mixed j k))
    (hm : ∀ j k, Tendsto (fun i => (R i).eval (mixed j k)) u (𝓝 1)) : False := by
  obtain ⟨μ,hμ,hv⟩ := ha.limit hp
  haveI : μ.Regular := hμ
  have hs := hv.fixed hp (List.continuous_sum.comp fst_cont) h₁
  have hs' := hv.fixed hp (List.continuous_sum.comp snd_cont) h₂
  have hp₁ := ha.projection hp hv fst_cont snd_cont hP
    ((hs.and hs').mono fun w hw => ⟨⟨w.1.2,hw.1⟩,⟨w.2.2,hw.2⟩⟩)
  have hp₂ := hc.projection hp hv snd_cont fst_cont hP
    ((hs.and hs').mono fun w hw => ⟨⟨w.2.2,hw.2⟩,⟨w.1.2,hw.1⟩⟩)
  apply half_test_contradiction hP fst_cont.measurable snd_cont.measurable hp₁ hp₂
  · filter_upwards [hs,hs',he.odd hp fst_cont hv hs,he'.odd hp snd_cont hv hs']
      with w h h' h₃ h₄
    exact ⟨h,h₃,h',h₄⟩
  · exact fun j k => ((ht j k).tight hp h₁ h₂).transfer (mixed_cont j k) hp hv (hm j k)
  · exact hv.closed hp noAtoms_closed hn

#print axioms finite_contradiction
end EHReflect.Limit
