import EHReflect.Project
import EHReflect.RowSupport
import EHReflect.SmoothBump

/-! No limiting measure occurs in these conditions. The input is a
family of finite, positive sums over pairs of ordered log-part lists. -/
noncomputable section
namespace EHReflect.Limit
open Set MeasureTheory Filter Topology Four

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair}
    {a : Pair → Parts} {μ : Measure Pair}

def mixed (j k : ℕ) (w : Pair) :=
  Q (approximant j) (first w) * Q (approximant k) (last w)

theorem mixed_cont (j k : ℕ) : Continuous (mixed j k) :=
  ((Q_cont (profile_smooth (Four.width j)).continuous).comp fst_cont).mul
    ((Q_cont (profile_smooth (Four.width k)).continuous).comp snd_cont)

def unitRows (u : Ultrafilter ι) (R : ι → Row β Pair) (a : Pair → Parts) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (u : Filter ι), Holds (R i) (fun w => |(a w).sum-1| ≤ ε)

def evenRows (u : Ultrafilter ι) (R : ι → Row β Pair) (a : Pair → Parts) : Prop :=
  ∀ n : ℕ, Even (n+1) → ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in (u : Filter ι), (R i).mass {w | ρ < inner w ∧ (a w).length = n+1} ≤ ε

def smallRows (u : Ultrafilter ι) (R : ι → Row β Pair) (g : Pair → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ i in (u : Filter ι),
    (R i).eval ({w | inner w < ρ}.indicator fun w => |g w|) ≤ ε

theorem smallRows.tight {g : Pair → ℝ} (h : smallRows u R g)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (h₁ : unitRows u R first) (h₂ : unitRows u R last) : Tight u R g := by
  intro ε hε
  obtain ⟨ρ,hρ,hρ',h₀⟩ := h ε hε
  have hc := compact_core hρ hρ'.le 2
  refine ⟨_,hc.prod hc,?_⟩
  filter_upwards [hp,h₁ 1 one_pos,h₂ 1 one_pos,h₀] with i hi ha hc hm
  apply le_trans _ hm
  apply Finset.sum_le_sum
  intro b hb
  by_cases hw : (R i).w b = 0
  · rw [hw,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (hi b hb)
  have hs := (abs_le.mp (ha b hb hw)).2
  have ht := (abs_le.mp (hc b hb hw)).2
  generalize (R i).point b = w at hs ht ⊢
  by_cases hx : inner w < ρ
  · rw [indicator_of_mem (show w ∈ {w | inner w < ρ} from hx)]
    exact indicator_le_self' (fun x _ => abs_nonneg (g x)) w
  · obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_of_not_gt hx)
    have hk : w ∈ core ρ 2 ×ˢ core ρ 2 :=
      ⟨⟨h₁,show (first w).sum ≤ 2 by linarith⟩,⟨h₂,show (last w).sum ≤ 2 by linarith⟩⟩
    rw [indicator_of_not_mem (show w ∉ (core ρ 2 ×ˢ core ρ 2)ᶜ from fun hx => hx hk),
      indicator_of_not_mem (show w ∉ {w | inner w < ρ} from hx)]

theorem evenRows.odd [μ.Regular] (h : evenRows u R a)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos) (ha : Continuous a)
    (hv : Vague u (fun i => (R i).eval) μ) (hs : ∀ᵐ w ∂μ, (a w).sum = 1) :
    ∀ᵐ w ∂μ, Odd (a w).length := by
  have hem (n : ℕ) : ∀ᵐ w ∂μ, Even (n+1) → (a w).length ≠ n+1 := by
    by_cases hn : Even (n+1)
    · suffices hh : μ {w | (a w).length = n+1} = 0 by
        have he : ∀ᵐ w ∂μ, (a w).length ≠ n+1 := by
          rw [ae_iff]; simpa using hh
        exact he.mono fun _ hw _ => hw
      apply hv.zero hp ((isOpen_discrete ({n+1} : Set ℕ)).preimage (parts_length.comp ha))
      intro K hK ε hε
      obtain ⟨ρ,hρ,hρ',hh⟩ := compact_floor hK
      filter_upwards [hp,h n hn ρ hρ hρ' ε hε] with i hi hm
      exact (Row.mass_mono (t:={w | ρ < inner w ∧ (a w).length = n+1}) hi (fun w hw => ⟨hh w hw.1,hw.2⟩)).trans hm
    · exact Eventually.of_forall fun _ h' => (hn h').elim
  filter_upwards [ae_all_iff.mpr hem,hs] with w he hsum
  rcases Nat.even_or_odd (a w).length with h'|h'
  · have hn : (a w).length ≠ 0 := by
      intro hh
      rw [List.length_eq_zero_iff.mp hh,List.sum_nil] at hsum
      exact zero_ne_one hsum
    obtain ⟨n,hne⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hne] at h'
    exact (he n h' hne).elim
  · exact h'

#print axioms smallRows.tight
#print axioms evenRows.odd
end EHReflect.Limit
