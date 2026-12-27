import EHReflect.PairEnd
import EHReflect.SieveSquare
import EHReflect.ForwardZero

/-! Recovering the even-rank assertion on the unweighted switched rows
from moments with a square in the opposite column. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments Path

def marked (a c : Pair → Parts) (b : ℝ) (n : ℕ) (f : Parts → ℝ) (w : Pair) :=
  if (a w).length = n+1 then
    ((n+1).factorial:ℝ) * (a w).prod * f (a w) * square b (c w)
  else 0

def Facing (a c : Pair → Parts) :=
  ∀ w, posList (a w) ∧ inner w ≤ least (a w) ∧ inner w ≤ least (c w)

theorem forwardFacing : Facing first last := fun w => ⟨w.1.2,min_le_left _ _,min_le_right _ _⟩
theorem reverseFacing : Facing last first := fun w => ⟨w.2.2,min_le_right _ _,min_le_left _ _⟩

theorem prod_least {l : Parts} {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (h : ρ ≤ least l) : ρ^l.length ≤ l.prod := by
  have hl := (least_ge hρ').mp h
  clear h
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl'⟩ := List.forall_mem_cons.mp hl
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul hx (ih hl') (pow_nonneg hρ.le _) (hρ.le.trans hx)

variable {a c : Pair → Parts} {n : ℕ} {ρ b : ℝ}

theorem marked_nn (h : Facing a c) (b : ℝ) (n : ℕ) {f : Parts → ℝ}
    (hf : ∀ l, posList l → 0 ≤ f l) (w : Pair) : 0 ≤ marked a c b n f w := by
  unfold marked
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pos_product (h w).1).le) (hf _ (h w).1)) (square_nn _ _)
  · exact le_rfl

theorem marked_prod (h : Facing a c) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hb : 0 < b) (hbρ : b ≤ ρ) (n : ℕ) (w : Pair) :
    (ρ^(n+1))^2 * ({w | ρ < inner w ∧ (a w).length = n+1}.indicator (fun _ => 1) w)
      ≤ marked a c b n List.prod w := by
  by_cases hw : w ∈ {w | ρ < inner w ∧ (a w).length = n+1}
  · obtain ⟨hp,ha,hc⟩ := h w
    have ht := prod_least hρ hρ'.le (hw.1.le.trans ha)
    rw [hw.2] at ht
    have hz := square_rough hb (hbρ.trans hρ'.le) ((hbρ.trans hw.1.le).trans hc)
    rw [indicator_of_mem hw,mul_one,marked,if_pos hw.2,hz,mul_one,sq]
    have h₁ : (1:ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_pos (n+1)
    exact mul_le_mul (ht.trans (le_mul_of_one_le_left (pos_product hp).le h₁))
      ht (by positivity) (mul_nonneg (by positivity) (pos_product hp).le)
  rw [indicator_of_not_mem hw,mul_zero]
  exact marked_nn h b n (fun _ hl => (pos_product hl).le) w

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  simpa [width] using (rad_zero.pow 64)

theorem band_zero : Tendsto band atTop (𝓝 0) := by
  simpa [band] using (rad_zero.pow 50)

variable {ι β : Type*} {u : Ultrafilter ℕ} {v : Ultrafilter ι} {R : ℕ × ι → Row β Pair}
    {A : ℝ} {M : ℕ → ℝ} {d e : ℕ → Parts → ℝ}

theorem marked_even (hu : (u : Filter ℕ) ≤ atTop)
    (h : Facing a c) (hp : ∀ᶠ i in (nested u v : Filter (ℕ × ι)), (R i).Pos)
    (hA : 0 ≤ A)
    (ha : ∀ᶠ m in atTop,
      Completion (d m) (M m) (width m) 0 A ∧
      (∀ᵐ t ∂simplex 2 1, d m t = 0) ∧
      e m [1]*switchWindow (band m) = switchMoment (d m) (band m) ∧
      Completion (e m) (M m) (width m) (2*band m) A)
    (hm : ∀ n, ∀ᶠ m in atTop,
      Tendsto (fun j => (R (m,j)).eval (marked a c (width m) n List.prod))
        v (𝓝 (productMass (e m) n))) :
    evenRows (nested u v) R a := by
  intro n hn ρ hρ hρ' ε hε
  have hh : Tendsto (fun i => (R i).eval (marked a c (width i.1) n List.prod))
      (nested u v) (𝓝 0) :=
    nested_tendsto ((hm n).filter_mono hu)
      ((even_product_zero hA ha n hn).mono_left hu)
  have hb : ∀ᶠ i in (nested u v : Filter (ℕ × ι)), 0 < width i.1 ∧ width i.1 ≤ ρ := by
    rw [nested_eventually]
    apply Filter.Eventually.filter_mono hu
    filter_upwards [eventually_ge_atTop 2,width_zero.eventually (gt_mem_nhds hρ)] with m h₁ h₂
    exact Eventually.of_forall fun _ => ⟨width_pos h₁,h₂.le⟩
  have hc : 0 < (ρ^(n+1))^2 := by positivity
  filter_upwards [hp,hb,hh.eventually (gt_mem_nhds (mul_pos hc hε))] with i hi hw hh'
  apply le_of_mul_le_mul_left _ hc
  apply le_trans _ hh'.le
  rw [Row.mass,← Row.smul]
  exact Row.mono hi fun _ _ => marked_prod h hρ hρ' hw.1 hw.2 n _

#print axioms marked_even
end EHReflect.Limit
