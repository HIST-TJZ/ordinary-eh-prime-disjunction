import EHReflect.ResolutionTests
import EHReflect.QuantHalf

/-! At a positive resolution, retain only rough, odd points. The auxiliary
sieve is frozen below the roughness scale. No bound on the full row mass
is required. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology Limit Four MeasureTheory Finset Set

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {a c : Pair → Parts} {ρ A τ : ℝ}

def Retain (ρ : ℝ) (w : Pair) :=
  ρ ≤ inner w ∧ Odd (first w).length ∧ Odd (last w).length

open scoped Classical in
def trim (ρ : ℝ) (r : Row β Pair) : Row β Pair :=
  {r with w := fun k => if Retain ρ (r.point k) then r.w k else 0}

theorem trim_eval (ρ : ℝ) (r : Row β Pair) (f : Pair → ℝ) :
    (trim ρ r).eval f = r.eval ({w | Retain ρ w}.indicator f) := by
  unfold trim Row.eval
  apply sum_congr rfl
  intro b hb
  by_cases h : Retain ρ (r.point b) <;> simp [Set.indicator,h]

theorem trim_pos (ρ : ℝ) {r : Row β Pair} (hr : r.Pos) : (trim ρ r).Pos := by
  intro b hb
  simp only [trim]
  split
  · exact hr b hb
  · exact le_rfl

theorem trim_holds (ρ : ℝ) {r : Row β Pair} {p : Pair → Prop} (h : Holds r p) :
    Holds (trim ρ r) p := by
  intro b hb hw
  apply h b hb
  intro he
  exact hw (by simp [trim,he])

theorem trim_retains (ρ : ℝ) (r : Row β Pair) :
    Holds (trim ρ r) (Retain ρ) := by
  intro b hb hw
  by_contra h
  exact hw (if_neg h)

theorem trim_unit (ρ : ℝ) (h : unitRows u R a) :
    unitRows u (fun i => trim ρ (R i)) a :=
  fun ε he => (h ε he).mono fun _ hi => trim_holds ρ hi

theorem length_ceiling (ha : Facing a c) {w : Pair}
    (hρ' : ρ ≤ 1) (hw : ρ ≤ inner w) (hs : |(a w).sum-1| ≤ 1)
    {n : ℕ} (hn : (a w).length = n+1) : rankFactor n * ρ ≤ 2 := by
  have h := min_sum ((least_ge hρ').mp (hw.trans (ha w).2.1))
  rw [hn,Nat.cast_add,Nat.cast_one] at h
  unfold rankFactor
  exact h.trans (by linarith only [(abs_le.mp hs).2])

theorem trim_upper (hρ' : ρ ≤ 1)
    (hτ : 0 < τ) (hτ' : τ ≤ ρ/400) (hA : 0 ≤ A)
    (ha : Facing a c) (hp : ∀ᶠ i in (u : Filter ℕ), (R i).Pos)
    (hs : unitRows u R a)
    (hu : ∀ d, ρ/400 ≤ d → d + τ < 1/12 → UpperRanks u R a c d τ A) :
    ColumnBound u (fun i => trim ρ (R i)) a c A := by
  intro n b hb hbn f hf h₀ ε hε
  have hi : 0 ≤ ∫ l, f l ∂simplex n 1 := integral_nonneg h₀
  by_cases hn : rankFactor n * ρ ≤ 2
  · let d := max b (ρ/400)
    have hd : b ≤ d := le_max_left _ _
    have hd' : ρ/400 ≤ d := le_max_right _ _
    have hd₀ := hb.trans_le hd
    have hr : 1 ≤ rankFactor n := by unfold rankFactor; simp
    have hd₁ : 100*d*rankFactor n ≤ 1 := by
      rcases le_total b (ρ/400) with h|h
      · rw [show d = ρ/400 from max_eq_right h]
        linarith only [hn]
      · rwa [show d = b from max_eq_left h]
    have hd₂ : 50*(d+τ)*rankFactor n ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right (hτ'.trans hd') (zero_le_one.trans hr)
      linarith only [hd₁,h]
    have hd₃ : d+τ < 1/12 := by
      have hh := le_mul_of_one_le_right (show 0 ≤ 50*(d+τ) by positivity) hr
      linarith only [hh,hd₂]
    filter_upwards [hp,(hu d hd' hd₃ n).exact hs (add_pos hd₀ hτ) hd₂ f hf h₀ ε hε] with i hpi hui
    rw [trim_eval]
    refine le_trans (Row.mono hpi (g:=marked a c d n f) ?_) (hui.trans ?_)
    · intro k hk
      generalize (R i).point k = w
      by_cases hw : Retain ρ w
      · rw [indicator_of_mem (show w ∈ {w | Retain ρ w} from hw)]
        rcases le_total b (ρ/400) with h|h
        · have hdu : d ≤ ρ := by rw [show d = ρ/400 from max_eq_right h]; linarith
          have hds := hdu.trans (hw.1.trans (ha w).2.2)
          simp only [marked,square_rough hb (hd.trans (hdu.trans hρ')) (hd.trans hds),
            square_rough hd₀ (hdu.trans hρ') hds,le_refl]
        · rw [show d = b from max_eq_left h]
      · rw [indicator_of_not_mem (show w ∉ {w | Retain ρ w} from hw)]
        exact marked_nn ha d n (fun l _ => h₀ l) w
    · exact add_le_add_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hA hb hd) hi) _
  filter_upwards [hp,hs 1 one_pos] with i hpi hsi
  rw [trim_eval]
  have he : (R i).eval ({w | Retain ρ w}.indicator (marked a c b n f)) = 0 := by
    apply sum_eq_zero
    intro k hk
    by_cases hw : (R i).w k = 0
    · rw [hw,zero_mul]
    by_cases h : Retain ρ ((R i).point k)
    · have hne : (a ((R i).point k)).length ≠ n+1 :=
        fun hl => hn (length_ceiling ha hρ' h.1 (hsi k hk hw) hl)
      simp [Set.indicator,h,marked,hne]
    · simp [Set.indicator,h]
  rw [he]
  exact add_nonneg (mul_nonneg (div_nonneg hA hb.le) hi) hε.le

#print axioms trim_upper
end EHReflect.Resolution
