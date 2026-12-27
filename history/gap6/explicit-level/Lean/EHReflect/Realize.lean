import EHReflect.SymmetricRep

/-! Symmetric bounded versions from the genuine ordered empirical tests. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Parts} {n : ℕ}
    {C : ℝ} {d : Parts → ℝ}

def Invariant (u : Ultrafilter ι) (R : ι → Row β Parts) (n : ℕ) : Prop :=
  ∀ i ≤ n, ∀ f : Parts → ℝ, Continuous f →
    ∀ᶠ j in (u : Filter ι), (R j).eval (f ∘ back i) = (R j).eval f

theorem bounded_test (hC : 0 ≤ C) (hd : Measurable d) (h : ∀ l, 0 ≤ d l ∧ d l ≤ C) :
    AllTests d :=
  fun _ => ⟨hd,C,hC,fun l _ _ => by rw [abs_of_nonneg (h _).1]; exact (h _).2⟩

theorem Realizes.invariant (h : Realizes u R n d) (hi : Invariant u R n)
    (hd : STest (n+1) d) (i : ℕ) (h₁ : i ≤ n) :
    ∀ᵐ l ∂simplex n 1, d (bring i l) = d l := by
  have h₂ := hd.rearrange (bring_meas i) (fun t ht => bring_perm (by omega))
  have he (k : Parts → ℝ) (hk : Continuous k) :
      (∫ l, d (bring i l) * k l ∂simplex n 1) = ∫ l, d l * k l ∂simplex n 1 := by
    have ht := hk.comp (back_cont i)
    have hr := bring_ok h₁ 1 zero_le_one le_rfl _ (hd.mul (continuous_STest ht _))
    have ha := tendsto_nhds_unique ((h _ ht).congr' (hi i h₁ k hk)) (h k hk)
    refine Eq.trans ?_ (hr.trans ha)
    apply integral_congr_ae
    filter_upwards [simplex_ae n 1] with l hl
    simp only [Function.comp_apply,back_bring (show i < l.length by omega)]
  have h₃ := signed_le h₂ hd fun k hk _ => (he _ hk).le
  have h₄ := signed_le hd h₂ fun k hk _ => (he _ hk).ge
  exact (h₃.and h₄).mono fun _ hl => le_antisymm hl.1 hl.2

theorem Limited.symmetric (h : Limited u R n C) (hC : 0 ≤ C)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (hk : ∃ K : Set Parts, IsCompact K ∧ ∀ᶠ i in (u : Filter ι), Holds (R i) (· ∈ K))
    (hi : Invariant u R n) :
    ∃ d : Parts → ℝ, Measurable d ∧ (∀ l, 0 ≤ d l ∧ d l ≤ C) ∧
      SymmetricTest d ∧ Realizes u R n d := by
  obtain ⟨d,hd,hb,hr⟩ := h.density hC hp hk
  refine ⟨canonical d,canonical_meas hd,canonical_bounds hC hb,canonical_symm d,?_⟩
  have he := canonical_ae (hr.invariant hi (bounded_test hC hd hb _))
  intro f hf
  have h' : (∫ l, canonical d l * f l ∂simplex n 1) = ∫ l, d l * f l ∂simplex n 1 := by
    apply integral_congr_ae
    filter_upwards [he] with l hl
    simp only [hl]
  rw [h']
  exact hr _ hf

#print axioms Realizes.invariant
#print axioms Limited.symmetric
end EHReflect.Limit
