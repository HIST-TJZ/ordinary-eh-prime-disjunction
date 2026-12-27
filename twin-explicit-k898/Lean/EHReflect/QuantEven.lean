import EHReflect.QuantMixed

/-! Finite summation over all even ranks on the compact rough region. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology MeasureTheory Limit Four Set Finset

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {ρ B : ℝ} {a c : Pair → Parts}

def evenPatch (ρ : ℝ) (a : Pair → Parts) (n : ℕ) :=
  {w | ρ/2 < inner w ∧ (a w).length = n+1}

def RankSmall (u : Ultrafilter ℕ) (R : ℕ → Row β Pair)
    (a : Pair → Parts) (ρ B : ℝ) : Prop :=
  ∀ n, n < maxRank ρ → Even (n+1) → ∀ᶠ i in (u : Filter ℕ),
    (R i).mass (evenPatch ρ a n) ≤ B

theorem maxRank_pos (hρ : 0 < ρ) : 0 < maxRank ρ :=
  Nat.ceil_pos.mpr (by positivity)

theorem mass_sum_bound {r : Row β Pair} (hp : r.Pos)
    {s : Set Pair} {D : Finset ℕ} {g : ℕ → Set Pair}
    (hc : ∀ b ∈ r.tab, r.w b ≠ 0 → r.point b ∈ s → ∃ n ∈ D, r.point b ∈ g n) :
    r.mass s ≤ ∑ n ∈ D, r.mass (g n) := by
  unfold Row.mass Row.eval
  rw [sum_comm (s := D)]
  apply sum_le_sum
  intro j hj
  rw [← mul_sum]
  by_cases hw : r.w j = 0
  · simp [hw]
  apply mul_le_mul_of_nonneg_left _ (hp j hj)
  have hn (n : ℕ) (_ : n ∈ D) : 0 ≤ (g n).indicator (fun _ => (1:ℝ)) (r.point j) :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hs : r.point j ∈ s
  · obtain ⟨n,hnd,hng⟩ := hc j hj hw hs
    rw [indicator_of_mem hs]
    exact (indicator_of_mem hng (fun _ => (1:ℝ))).symm.le.trans (single_le_sum hn hnd)
  rw [indicator_of_not_mem hs]
  exact sum_nonneg hn

theorem removed_small (ha : Facing a c) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hB : 0 ≤ B)
    (hp : ∀ᶠ i in (u : Filter ℕ), (R i).Pos) (hs : unitRows u R a)
    (he : RankSmall u R a ρ B) :
    ∀ᶠ i in (u : Filter ℕ), (R i).mass (removed ρ a) ≤ (maxRank ρ:ℝ)*B := by
  let D := (range (maxRank ρ)).filter (fun n => Even (n+1))
  have hb : ∀ᶠ i in (u : Filter ℕ), ∀ n ∈ D, (R i).mass (evenPatch ρ a n) ≤ B :=
    (eventually_all_finset _).mpr fun n hn => he n (mem_range.mp (mem_filter.mp hn).1)
      (mem_filter.mp hn).2
  filter_upwards [hp,hs (1/2) (by norm_num),hb] with i hi hsi hbi
  have hh : ∑ n ∈ D, (R i).mass (evenPatch ρ a n) ≤ (maxRank ρ:ℝ)*B := by
    refine (sum_le_sum hbi).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hd : D.card ≤ maxRank ρ := (card_filter_le _ _).trans_eq (card_range _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hB
  apply le_trans _ hh
  apply mass_sum_bound hi
  intro b hbi hw h
  have ht := hsi b hbi hw
  generalize (R i).point b = w at ht h ⊢
  have hs₂ := (abs_le.mp ht).2
  have hl := rank_bound hρ hρ' (show (a w).sum ≤ 2 by linarith only [hs₂]) (h.1.trans (ha w).2.1)
  have hl' : (a w).length ≠ 0 := by
    intro hz
    rw [List.length_eq_zero_iff.mp hz,List.sum_nil] at ht
    norm_num at ht
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hl'
  have he : Even (n+1) := by rw [show n+1 = (a w).length from hn.symm]; exact h.2
  refine ⟨n,mem_filter.mpr ⟨mem_range.mpr ?_,he⟩, (half_lt_self hρ).trans_le h.1, hn⟩
  exact (show n < (a w).length by omega).trans_le hl

def evenBudget (ρ : ℝ) := (8 * maxMixed ρ * (maxRank ρ:ℝ))⁻¹

theorem evenBudget_pos (hρ : 0 < ρ) : 0 < evenBudget ρ := by
  have ha := maxRank_pos hρ
  have hb := maxMixed_pos ρ
  unfold evenBudget
  positivity

theorem loss_budget (hρ : 0 < ρ) :
    maxMixed ρ * ((maxRank ρ:ℝ)*evenBudget ρ + (maxRank ρ:ℝ)*evenBudget ρ) = 1/4 := by
  have ha : (maxRank ρ : ℝ) ≠ 0 := by exact_mod_cast (maxRank_pos hρ).ne'
  have hb := (maxMixed_pos ρ).ne'
  unfold evenBudget
  field_simp
  ring

#print axioms removed_small
#print axioms loss_budget
end EHReflect.Resolution
