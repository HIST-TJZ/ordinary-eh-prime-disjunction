import EHReflect.TowerConclusion

/-! Use a synthetic budget parameter for the low ranks and keep the genuine roughness cutoff in the support restriction. -/
noncomputable section
namespace EHReflect.Resolution.Tilt
open Filter Topology MeasureTheory Limit Four Arithmetic Path Finset Set Tower

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {a c : Pair → Parts} {ρ α δ : ℝ} {r n m : ℕ}

def discarded (ρ : ℝ) (r : ℕ) (a : Pair → Parts) : Set Pair :=
  {w | ρ ≤ inner w ∧ Even (a w).length ∧ (a w).length ≤ r}

def Low (u : Ultrafilter ℕ) (R : ℕ → Row β Pair)
    (a : Pair → Parts) (ρ α : ℝ) (r : ℕ) : Prop :=
  ∀ n, n < r → Even (n+1) → ∀ᶠ i in (u : Filter ℕ),
    (R i).mass (evenPatch ρ a n) ≤ evenBudget α

theorem lowCost (hρ : 0 < ρ) (hα : 0 < α) (hr : r ≤ maxRank α)
    (hp : ∀ᶠ i in (u : Filter ℕ), (R i).Pos) (hs : unitRows u R a)
    (he : Low u R a ρ α r) :
    ∀ᶠ i in (u : Filter ℕ), (R i).mass (discarded ρ r a) ≤ (maxRank α:ℝ)*evenBudget α := by
  let D := (range r).filter (fun n => Even (n+1))
  have hb : ∀ᶠ i in (u : Filter ℕ), ∀ n ∈ D, (R i).mass (evenPatch ρ a n) ≤ evenBudget α :=
    (eventually_all_finset _).mpr fun n hn => he n (mem_range.mp (mem_filter.mp hn).1)
      (mem_filter.mp hn).2
  filter_upwards [hp,hs (1/2) (by norm_num),hb] with i hi hsi hbi
  have hh : ∑ n ∈ D, (R i).mass (evenPatch ρ a n) ≤ (maxRank α:ℝ)*evenBudget α := by
    refine (sum_le_sum hbi).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hd : D.card ≤ maxRank α :=
      ((card_filter_le _ _).trans_eq (card_range _)).trans hr
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (evenBudget_pos hα).le
  apply le_trans _ hh
  apply mass_sum_bound hi
  intro b hbi hw h
  have ht := hsi b hbi hw
  generalize (R i).point b = w at ht h ⊢
  have hl' : (a w).length ≠ 0 := by
    intro hz
    rw [List.length_eq_zero_iff.mp hz,List.sum_nil] at ht
    norm_num at ht
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hl'
  have he : Even (n+1) := by rw [show n+1 = (a w).length from hn.symm]; exact h.2.1
  have hr' : (a w).length ≤ r := h.2.2
  exact ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩, (half_lt_self hρ).trans_le h.1, hn⟩

structure Window (ρ α : ℝ) (r : ℕ) : Prop where
  pos : 0 < ρ
  small : ρ < 1
  acc : 0 < α
  cap : r ≤ maxRank α
  product : (α/2)^maxRank α ≤ (ρ/2)^r

theorem Window.reserve (h : Window ρ α r) (hn : n < r) :
    room α + room α < ((ρ/2)^(n+1))^2 * evenBudget α := by
  have he := evenBudget_pos h.acc
  have hb := h.product.trans (pow_le_pow_of_le_one (half_pos h.pos).le
    (show ρ/2 ≤ 1 by linarith only [h.small]) (show n+1 ≤ r from hn))
  have hv := pow_nonneg (half_pos h.acc).le (maxRank α)
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hb 2) he.le
  unfold room
  have hp : 0 < ((α/2)^maxRank α)^2 * evenBudget α :=
    mul_pos (pow_pos (pow_pos (half_pos h.acc) _) _) he
  linarith only [hp,ht]

theorem patchPaid {s : Bool} {c : Parts → ℝ} (hm : 2 ≤ m) (h : Window ρ α r)
    (hb : Path.width m ≤ ρ/2) (hn : n < r)
    (hp : ∀ᶠ i in (u : Filter ℕ), (R i).Pos)
    (ht : Tendsto (fun i => (R i).eval
      (marked (choice s) (choice (!s)) (Path.width m) n List.prod)) u
      (𝓝 (Moments.productMass c n)))
    (hc : Moments.productMass c n ≤ room α + room α) :
    ∀ᶠ i in (u : Filter ℕ), (R i).mass (evenPatch ρ (choice s) n) ≤ evenBudget α := by
  have hq := hc.trans_lt (h.reserve hn)
  filter_upwards [hp,ht.eventually (gt_mem_nhds hq)] with i hi hh
  apply le_of_mul_le_mul_left _
    (pow_pos (pow_pos (half_pos h.pos) (n+1)) 2)
  apply le_trans _ hh.le
  rw [Row.mass,← Row.smul]
  exact Row.mono hi fun _ _ => marked_prod (choice_facing s) (half_pos h.pos)
    (by linarith only [h.small]) (Path.width_pos hm) hb n _

#print axioms lowCost
#print axioms Window.reserve
#print axioms patchPaid

end EHReflect.Resolution.Tilt
