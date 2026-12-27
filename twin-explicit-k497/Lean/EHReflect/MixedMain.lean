import EHReflect.PlainTest
import EHReflect.ActualLimit
import EHReflect.BoardEnd

/-! The signed mixed row is fully proved for the real reflection
boards from ordinary Elliott--Halberstam. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology

def halfLane (j : ℕ) := Lane.linear (Four.approximant j)

theorem half_ctrl (j : ℕ) :
    ∃ B : ℝ, (halfLane j).Controls B (1/2-Four.width j/2) := by
  obtain ⟨B,hB⟩ := Four.approximant_cost j 0
  exact ⟨B,Lane.linear_ctrl hB.bound (fun _ ht => Four.profile_zero (Four.width_pos _) ht.le)⟩

theorem half_norm (j : ℕ) :
    Tendsto (fun X => Test.norm X (halfLane j)) atTop (𝓝 1) :=
  single_approximant j

variable {ι : Type*} {S : ι → ℕ} {u : Ultrafilter ι} {d : ℝ}

theorem mixed_at (he : OrdinaryEH) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i)) (j k : ℕ)
    (hd : 0 < d) (hd' : d ≤ 1/12)
    (hl : 2*d ≤ (Four.width j + Four.width k)/4) :
    Tendsto (fun i => ((board (S i)).switched d).eval (mixed j k)) u (𝓝 1) := by
  let J := Test.purePair (halfLane j) (halfLane k)
  let δ := (Four.width j + Four.width k)/4
  let o := Mode.reverse false d
  have ho : o.Allowed := ⟨hd,hd'⟩
  have hδ : 0 < δ := by unfold δ; linarith [Four.width_pos j,Four.width_pos k]
  obtain ⟨A,hA⟩ := half_ctrl j
  obtain ⟨B,hB⟩ := half_ctrl k
  have ht : ∀ᶠ i in (u : Filter ι), J.ShortTest o (S i) 0 {1} δ (A*B) := by
    filter_upwards [hS.eventually window_eventual] with i hi
    apply Test.pair_short hA hB _ hi.log_pos
    change _ ≤ 1-2*d-δ
    unfold δ
    linarith only [hl]
  have hv : Tendsto (fun i => J.value (S i) 0 {1}) u (𝓝 1) := by
    simp only [J,Test.pair_value]
    simpa only [one_mul] using ((half_norm j).comp hS).mul ((half_norm k).comp hS)
  have hh := Test.observe_limit (J:=fun _ => J) (K:=fun _ => {1}) he ho hδ hS hX ht hv
  apply hh.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only [J]
  rw [Mode.count_mixed hd hd',Test.pair_observed]
  rfl

theorem Board.mk_mixedMain (E : ι → Board)
    (h : ∀ j k, ∃ a : ℝ, 0 < a ∧ ∀ d, 0 < d → d ≤ 1/12 → d < a →
      Tendsto (fun i => ((E i).switched d).eval (mixed j k)) u (𝓝 1)) :
    mixedMain u (Board.changes E) := by
  intro j k
  obtain ⟨a,ha,hh⟩ := h j k
  simp only [Board.changes]
  filter_upwards [eventually_ge_atTop 2,Limit.band_zero.eventually (gt_mem_nhds ha)] with m hm hl
  exact hh _ (Path.band_pos hm) (Path.band_limit hm) hl

theorem mixed_main (he : OrdinaryEH) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i)) :
    mixedMain u (Board.changes (fun i => board (S i))) := by
  apply Board.mk_mixedMain
  intro j k
  have hp : 0 < (Four.width j+Four.width k)/8 := by
    linarith [Four.width_pos j,Four.width_pos k]
  exact ⟨_,hp,fun _ hd hd' hl => mixed_at he hS hX j k hd hd' (by linarith only [hl])⟩

#print axioms mixed_main
end EHReflect.Arithmetic
