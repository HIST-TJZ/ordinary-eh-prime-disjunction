import EHReflect.TiltSum

/-! Each side pays its own exponential rank cost. No joint distribution of the two lists is used. -/
noncomputable section
namespace EHReflect.Resolution.Tilt
open Filter Topology MeasureTheory Limit Four Arithmetic Path Finset Set Tower

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {a c : Pair → Parts} {ρ A δ : ℝ} {r m : ℕ} {T : Tables β}

def high (ρ : ℝ) (r : ℕ) (a c : Pair → Parts) :=
  Four.dy r • moment ρ (ρ/400) a c 8

def priceHigh (A ρ : ℝ) (r : ℕ) := Four.dy r * total A ρ (ρ/400) 8

theorem high_nn (ρ : ℝ) (r : ℕ) (a c : Pair → Parts) (w : Pair) :
    0 ≤ high ρ r a c w := mul_nonneg (dy_pos r).le (moment_nn _ _ _ _ _ _)

theorem high_ge (ha : Facing a c) (hρ : 0 < ρ) {w : Pair} (hw : ρ ≤ inner w)
    (hl : r ≤ (a w).length) :
    (2:ℝ)^(a w).length * 2^(a w).length ≤ high ρ r a c w := by
  have hc : ρ/400 ≤ least (c w) := by linarith only [hρ,hw,(ha w).2.2]
  have he : w ∈ {w | ρ ≤ least (a w) ∧ ρ/400 ≤ least (c w)} :=
    ⟨hw.trans (ha w).2.1,hc⟩
  rw [high,Pi.smul_apply,smul_eq_mul,moment,indicator_of_mem he,
    Four.dy,one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  push_cast
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl) (by positivity)).trans
  rw [← mul_pow,← mul_pow]
  norm_num

theorem high_pair {w : Pair} (hρ : 0 < ρ) (hw : ρ ≤ inner w)
    (hx : r < (first w).length ∨ r < (last w).length) (j k : ℕ) :
    |mixed j k w| ≤ high ρ r first last w + high ρ r last first w := by
  rw [mixed,abs_mul]
  have hu := approximant_Q j w.1.2 (le_refl 0)
  have hv := approximant_Q k w.2.2 (le_refl 0)
  have hm : |Q (approximant j) (first w)| * |Q (approximant k) (last w)| ≤
      2^(first w).length*2^(last w).length := mul_le_mul hu hv (abs_nonneg _) (by positivity)
  apply hm.trans
  rcases le_total (first w).length (last w).length with h|h
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    have hl : r ≤ (last w).length := by omega
    exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans
      ((high_ge reverseFacing hρ hw hl).trans (le_add_of_nonneg_left (high_nn _ _ _ _ _)))
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    have hl : r ≤ (first w).length := by omega
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
      ((high_ge forwardFacing hρ hw hl).trans (le_add_of_nonneg_right (high_nn _ _ _ _ _)))

theorem high_estimate {cst : Rates} (he : Evidence u cst δ T) (s : Bool)
    (hm : 2 ≤ m) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hd : δ ≤ ρ/400)
    (hb : 2*Path.band m ≤ ρ/400) (r : ℕ) :
    ∀ᶠ i in (u : Filter ℕ),
      (T.switched m i).eval (high ρ r (choice s) (choice (!s))) ≤ priceHigh cst.A ρ r := by
  have hp := he.rear s m (at_step hm)
  have hy : 0 < ρ/400 := by positivity
  have hz : 0 < ρ/400+2*Path.band m := by have := Path.band_pos hm; positivity
  have ht := he.auxiliary s m (at_step hm) (ρ/400) hy hd (by linarith only [hb,hρ'])
  have hw : ρ/400+2*Path.band m ≤ ρ/200 := by linarith only [hb]
  filter_upwards [exponential ht hp.unit hp.pos (choice_facing s)
    cst.nn hy (by linarith only [hρ']) hz hρ hρ' hw 8] with i hi
  rw [high,Row.smul]
  exact mul_le_mul_of_nonneg_left hi (dy_pos r).le

#print axioms high_pair
#print axioms high_estimate

end EHReflect.Resolution.Tilt
