import EHReflect.GeoConclusion

/-! Arbitrary continuous nonnegative tests can be summed once the opposite projection has been established. This is a consequence of the proved upper bound. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {a c : Pair → Parts} {ρ b A τ : ℝ} {n : ℕ} {g : Parts → ℝ}

def gain (ρ b : ℝ) (a c : Pair → Parts) (g : Parts → ℝ) : Pair → ℝ :=
  {w | ρ ≤ least (a w) ∧ b ≤ least (c w)}.indicator (fun w => g (a w))

def piece (ρ b : ℝ) (a c : Pair → Parts) (g : Parts → ℝ) (n : ℕ) :=
  marked a c b n (unweight (ρ/2) n g)

theorem gain_nn (ρ b : ℝ) (a c : Pair → Parts) (hg : ∀ t, 0 ≤ g t) (w : Pair) :
    0 ≤ gain ρ b a c g w := indicator_nonneg (fun _ _ => hg _) _

theorem piece_nn (hρ : 0 < ρ) (ha : Facing a c) (hg : ∀ t, 0 ≤ g t) (n : ℕ) (w : Pair) :
    0 ≤ piece ρ b a c g n w :=
  marked_nn ha _ _ (fun l _ => unweight_nn (half_pos hρ) n hg l) w

theorem gain_le (ha : Facing a c) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hg : ∀ t, 0 ≤ g t) (w : Pair) (hs : |(a w).sum-1| ≤ 1/2) :
    gain ρ b a c g w ≤ ∑ n ∈ range (maxRank ρ), piece ρ b a c g n w := by
  have hp := fun n (_ : n ∈ range (maxRank ρ)) => piece_nn (b:=b) hρ ha hg n w
  by_cases hx : w ∈ {w | ρ ≤ least (a w) ∧ b ≤ least (c w)}
  · rw [gain,indicator_of_mem hx]
    have hl : (a w).length ≤ maxRank ρ :=
      rank_bound hρ hρ' (by linarith only [(abs_le.mp hs).2]) hx.1
    have hn : (a w).length ≠ 0 := by
      intro hz
      rw [List.length_eq_zero_iff.mp hz,List.sum_nil] at hs
      norm_num at hs
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero hn
    apply le_trans _ (single_le_sum hp (mem_range.mpr (show n < maxRank ρ by omega)))
    have h₂ : 2*(ρ/2) ≤ least (a w) := by linarith only [hx.1]
    rw [piece,marked,if_pos e,square_rough hb hb' hx.2,mul_one,
      recover (half_pos hρ) (by linarith only [hρ']) h₂ e]
  · rw [gain,indicator_of_not_mem hx]
    exact sum_nonneg hp

theorem testOne (h : UpperRanks u R a c b τ A) (hs : unitRows u R a)
    (hA : 0 ≤ A) (hb : 0 < b) (hd : 0 < b+τ)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hn : 50*(b+τ)*Four.rankFactor n ≤ 1)
    (hc : Continuous g) (hg : ∀ t, 0 ≤ g t) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in (u : Filter ℕ),
      (R i).eval (piece ρ b a c g n) ≤ A/b * natInt n (ρ/2) 1 g + ε := by
  have hp := half_pos hρ
  filter_upwards [(h n).exact hs hd hn _ (unweight_cont hp n hc)
    (unweight_nn hp n hg) ε he] with i hi
  exact hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (unweight_nat hp (by linarith only [hρ']) n hc hg) (div_nonneg hA hb.le)) _)

#print axioms gain_le
#print axioms testOne

end EHReflect.Resolution.Speed
