import EHReflect.PowerRows

/-! The two finite arithmetic inequalities imply all the marked
pointwise bounds used by the deterministic argument. -/
noncomputable section
namespace EHReflect.Limit
open MeasureTheory Filter Set Topology Moments

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair}
    {a c : Pair → Parts} {d : Parts → ℝ} {b τ M A : ℝ}

def UpperRanks (u : Ultrafilter ι) (R : ι → Row β Pair) (a c : Pair → Parts)
    (b τ A : ℝ) : Prop :=
  ∀ n, Limited u (samples R a c b (b+τ) n) n (A/b)

def PolynomialRows (u : Ultrafilter ι) (R : ι → Row β Pair) (a c : Pair → Parts)
    (b τ M A : ℝ) : Prop :=
  ∀ n : ℕ, ∀ f : Parts → ℝ, Continuous f → (∀ t, 0 ≤ f t) → Large (b+τ) f →
   ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (u : Filter ι),
     |(R i).eval (quadRow a c b n f) - dual n (quadMain M) f| ≤
       A*cutoff b τ/b * (∫ t, f t ∂simplex n 1) + ε ∧
     |(R i).eval (cubeRow a c b n f) - dual n (cubeMain M) f| ≤
       A*(cutoff b τ)^2/b * (∫ t, f t ∂simplex n 1) + ε

theorem Family.complete (h : Family u (samples R a c b (b+τ)) (A/b) d)
    (hs : unitRows u R a) (hδ : 0 < b+τ) (hm : 0 ≤ M ∧ M ≤ A/b)
    (hh : PolynomialRows u R a c b τ M A) : Completion d M b τ A := by
  refine ⟨h.tests,h.symm,fun _ => Eventually.of_forall fun t => (h.bounds t).1,
    fun _ => Eventually.of_forall (fun t => ?_),?_⟩
  · have hh' := h.bounds t
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro n
  have h₁ : ∀ᵐ t ∂simplex n 1, 200*(b+τ) < firstVal t →
      |quad M d t| ≤ A*cutoff b τ / b := by
    apply abs_local (quad_test h.tests M n) firstVal_cont
    intro k hk hp hz
    apply tendsto_upper (h.quadratic hs hδ n hk hz M).abs
    exact fun ε he => (hh n k hk hp hz ε he).mono fun _ hi => hi.1
  have h₂ : ∀ᵐ t ∂simplex n 1, 200*(b+τ) < firstVal t →
      |cubic M d t| ≤ A*(cutoff b τ)^2 / b := by
    apply abs_local (cubic_test h.tests M n) firstVal_cont
    intro k hk hp hz
    apply tendsto_upper (h.cubical hs hδ n hk hz M).abs
    exact fun ε he => (hh n k hk hp hz ε he).mono fun _ hi => hi.2
  filter_upwards [h₁,h₂] with t ht hu
  intro h₀
  have hy : 200*(b+τ) < firstVal t := by unfold cutoff at h₀; linarith
  exact ⟨ht hy,hu hy⟩

theorem fixed_density (hδ : 0 < b+τ) (hm : 0 ≤ M ∧ M ≤ A/b)
    (ha : Facing a c) (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (hs : unitRows u R a) (ho : ∀ᶠ i in (u : Filter ι), Ordered (R i) a c)
    (hb : UpperRanks u R a c b τ A) (hh : PolynomialRows u R a c b τ M A) :
    ∃ d : Parts → ℝ, Family u (samples R a c b (b+τ)) (A/b) d ∧ Completion d M b τ A := by
  obtain ⟨d,hd⟩ := column_family (hm.1.trans hm.2) ha hp hs ho hb
  exact ⟨d,hd,hd.complete hs hδ hm hh⟩

#print axioms Family.complete
#print axioms fixed_density
end EHReflect.Limit
