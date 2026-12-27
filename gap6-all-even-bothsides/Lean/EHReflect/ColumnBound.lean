import EHReflect.LocalCover

/-! The hypothesis on marked, single-column rows uses the same constant
for every rank. No joint distribution of factor lists is invoked. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Four Finset

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair}
    {a c : Pair → Parts} {A : ℝ}

def ColumnBound (u : Ultrafilter ι) (R : ι → Row β Pair) (a c : Pair → Parts) (A : ℝ) : Prop :=
  ∀ n : ℕ, ∀ b : ℝ, 0 < b → 100*b*rankFactor n ≤ 1 →
    ∀ f : Parts → ℝ, Continuous f → (∀ l, 0 ≤ f l) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (u : Filter ι),
      (R i).eval (marked a c b n f) ≤ A/b * (∫ l, f l ∂simplex n 1) + ε

theorem ColumnBound.layer_bound (h : ColumnBound u R a c A) (hA : 0 ≤ A)
    (p : ℕ × ℕ) (n : ℕ) {f : Parts → ℝ} (hf : Continuous f) (h₀ : ∀ l, 0 ≤ f l)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (u : Filter ι), (R i).eval (layer a c p n f) ≤
      (200*A)/dy p.2 * (rankFactor n * natInt n (low p.1/2) 1 f) + ε := by
  have hu := half_pos (low_pos p.1)
  filter_upwards [h n _ (aux_pos p.2 n) (aux_level p.2 n) _
    (unweight_cont hu n hf) (unweight_nn hu n h₀) ε he] with i hi
  apply le_trans hi
  rw [← mul_assoc,← layer_coeff]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (unweight_nat hu (half_low _) n hf h₀)
    (div_nonneg hA (aux_pos _ _).le)) ε

theorem ColumnBound.openRows (h : ColumnBound u R a c A) (hA : 0 ≤ A)
    (ha : Facing a c) (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (hs : unitRows u R a) : OpenRows u R a c (200*A) := by
  intro p
  let m := rankCap p.1
  refine ⟨m,?_⟩
  intro f hf _ hn ε he
  let δ := ε / (m+1:ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : (m:ℝ)*δ ≤ ε := by
    rw [show (m:ℝ)*δ = (m:ℝ)*ε/(m+1) by unfold δ; ring]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hh : ∀ᶠ i in (u : Filter ι), ∀ n ∈ range m,
      (R i).eval (layer a c p n f) ≤
        (200*A)/dy p.2 * (rankFactor n * natInt n (low p.1/2) 1 f) + δ :=
    (eventually_all_finset _).mpr fun n _ => h.layer_bound hA p n hf hn hd
  filter_upwards [hp,hs (1/2) (by norm_num),hh] with i hi h₂ h₃
  apply le_trans (layer_sum ha p hn hi h₂)
  apply le_trans (sum_le_sum h₃)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add_left hδ _

#print axioms ColumnBound.openRows
end EHReflect.Limit
