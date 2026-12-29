import EHReflect.MixedBandTotal

/-! The absolute mixed tail on the actual switched boards. The
radius is independent of all sufficiently small fixed switch scales. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology

variable {ι : Type*} {S : ι → ℕ} {u : Ultrafilter ι} {d : ℝ}

theorem tail_exact (hd : 0 < d) (hd' : d ≤ 1/12) (X j k : ℕ) (ρ : ℝ) :
    ((board X).switched d).eval ({w | inner w < ρ}.indicator fun w => |mixed j k w|) =
    (Mode.reverse false d).count (board X) (pairTail X ρ
      (Four.approximant j) (Four.approximant k)) := by
  rw [Mode.count_tail hd hd',board_L]
  apply congrArg ((Mode.reverse false d).count (board X))
  funext Y Z
  have hu (F : ℝ → ℝ) : rescale 1 F = F := by funext x; simp [rescale]
  simp only [pairTail,weightAt,bottom,hu]

theorem Board.mk_mixedTail (E : ι → Board)
    (h : ∀ j k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ d, 0 < d → d ≤ 1/12 → d < a → ∀ᶠ i in (u : Filter ι),
        ((E i).switched d).eval ({w | inner w < ρ}.indicator fun w => |mixed j k w|) ≤ ε) :
    mixedTail u (Board.changes E) := by
  intro j k ε hε
  obtain ⟨ρ,hρ,hρ',a,ha,hh⟩ := h j k ε hε
  refine ⟨ρ,hρ,hρ',?_⟩
  simp only [Board.changes]
  filter_upwards [eventually_ge_atTop 2,Limit.band_zero.eventually (gt_mem_nhds ha)] with m hm hl
  exact hh _ (Path.band_pos hm) (Path.band_limit hm) hl

theorem mixed_tail (he : OrdinaryEH) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i)) :
    mixedTail u (Board.changes (fun i => board (S i))) := by
  apply Board.mk_mixedTail
  intro j k ε hε
  obtain ⟨C,hC⟩ := shield_exists
  obtain ⟨B,hB⟩ := approx_profile j
  obtain ⟨D,hD⟩ := approx_profile k
  let r := min (Four.width j) (Four.width k) / 5
  have hr : 0 < r := div_pos (lt_min (Four.width_pos _) (Four.width_pos _)) (by norm_num)
  have h₁ : 5*r ≤ Four.width j := by
    unfold r
    linarith only [min_le_left (Four.width j) (Four.width k)]
  have h₂ : 5*r ≤ Four.width k := by
    unfold r
    linarith only [min_le_right (Four.width j) (Four.width k)]
  have hr' : r < 1 := by linarith only [h₁,Four.width_le j]
  let A := pairBudget B C r + pairBudget D C r
  have ht : Tendsto (fun J => 8 * Four.dy J * A) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (Four.dy_zero.const_mul 8).mul_const A
  obtain ⟨J,hJ⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨bandTop r J/4,div_pos (bandTop_pos hr J) (by norm_num),
    by linarith only [bandTop_le hr J,hr'],r/2,half_pos hr,?_⟩
  intro d hd hd' hu
  let o := Mode.reverse false d
  have ho : o.Allowed := ⟨hd,hd'⟩
  have hl : o.loss = 2*d := rfl
  have hp : 2*(1/2-Four.width j/2)+3*r ≤ 1-o.loss-r := by linarith only [hl,h₁,hu]
  have hq : 2*(1/2-Four.width k/2)+3*r ≤ 1-o.loss-r := by linarith only [hl,h₂,hu]
  filter_upwards [hX,hS.eventually (PairRoom.eventual he ho hr hr')] with i hi hs
  rw [tail_exact hd hd']
  exact ((hs hi).total hC hB hD hp hq J).trans hJ.le

#print axioms mixed_tail
end EHReflect.Arithmetic
