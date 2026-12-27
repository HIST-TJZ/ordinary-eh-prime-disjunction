import EHReflect.TowerConclusion

/-! Exponential moments for positive rough rows, one orientation at a time. -/
noncomputable section
namespace EHReflect.Resolution.Tilt
open Filter Topology MeasureTheory Limit Four Arithmetic Path Finset Set Tower

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {a c : Pair → Parts} {ρ b A τ : ℝ} {K n : ℕ}

def moment (ρ b : ℝ) (a c : Pair → Parts) (K : ℕ) : Pair → ℝ :=
  {w | ρ ≤ least (a w) ∧ b ≤ least (c w)}.indicator (fun w => (K:ℝ)^(a w).length)

def block (ρ b : ℝ) (a c : Pair → Parts) (K n : ℕ) :=
  marked a c b n (unweight (ρ/2) n (fun _ => (K:ℝ)^(n+1)))

theorem moment_nn (ρ b : ℝ) (a c : Pair → Parts) (K : ℕ) (w : Pair) :
    0 ≤ moment ρ b a c K w :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem block_nn (hρ : 0 < ρ) (ha : Facing a c) (K n : ℕ) (w : Pair) :
    0 ≤ block ρ b a c K n w :=
  marked_nn ha _ _ (fun l _ => unweight_nn (half_pos hρ) n (fun _ => by positivity) l) w

theorem moment_le (ha : Facing a c) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (K : ℕ) (w : Pair) (hs : |(a w).sum-1| ≤ 1/2) :
    moment ρ b a c K w ≤ ∑ n ∈ range (maxRank ρ), block ρ b a c K n w := by
  have hp := fun n (_ : n ∈ range (maxRank ρ)) => block_nn (b:=b) hρ ha K n w
  by_cases hx : w ∈ {w | ρ ≤ least (a w) ∧ b ≤ least (c w)}
  · rw [moment,indicator_of_mem hx]
    have hl : (a w).length ≤ maxRank ρ :=
      rank_bound hρ hρ' (by linarith only [(abs_le.mp hs).2]) hx.1
    have hn : (a w).length ≠ 0 := by
      intro hz
      rw [List.length_eq_zero_iff.mp hz,List.sum_nil] at hs
      norm_num at hs
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero hn
    apply le_trans _ (single_le_sum hp (mem_range.mpr (show n < maxRank ρ by omega)))
    have h₂ : 2*(ρ/2) ≤ least (a w) := by linarith only [hx.1]
    rw [block,marked,if_pos e,square_rough hb hb' hx.2,mul_one,
      recover (half_pos hρ) (by linarith only [hρ']) h₂ e,e]
  · rw [moment,indicator_of_not_mem hx]
    exact sum_nonneg hp

theorem estimateBlock (h : UpperRanks u R a c b τ A) (hs : unitRows u R a)
    (hA : 0 ≤ A) (hb : 0 < b) (hd : 0 < b+τ)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hn : 50*(b+τ)*rankFactor n ≤ 1)
    (K : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in (u : Filter ℕ),
      (R i).eval (block ρ b a c K n) ≤ A/b * (rankTilt K n *
        natInt n (ρ/2) 1 (fun _ => 1)) + ε := by
  have hp := half_pos hρ
  let f : Parts → ℝ := fun _ => (K:ℝ)^(n+1)
  have hc : Continuous f := continuous_const
  have hf : ∀ l, 0 ≤ f l := fun _ => by unfold f; positivity
  filter_upwards [(h n).exact hs hd hn _ (unweight_cont hp n hc)
    (unweight_nn hp n hf) ε he] with i hi
  apply hi.trans
  exact add_le_add_right (by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hA hb.le)
    apply (unweight_nat hp (by linarith only [hρ']) n hc hf).trans
    rw [← natInt_const_mul]
    simp only [f,rankTilt,mul_one,le_refl]) ε

#print axioms moment_le
#print axioms estimateBlock

end EHReflect.Resolution.Tilt
