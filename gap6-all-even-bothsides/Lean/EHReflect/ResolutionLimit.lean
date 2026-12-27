import EHReflect.RowEnd

/-! Stability of the abstract row estimates under a second ultrafilter.
The inner arithmetic rows can be unrelated at different outer indices.
The only number that has to be passed to the limit is their common
square-kernel mean at a given width. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology MeasureTheory Limit Moments

variable {ι κ β : Type*} {u : Ultrafilter ι} {v : Ultrafilter κ}
    {R : κ → ι → Row β Pair} {a c : Pair → Parts}
    {b τ A : ℝ} {M : κ → ℝ}

def diagonal (R : κ → ι → Row β Pair) (z : κ × ι) := R z.1 z.2

theorem diagonal_unit (h : ∀ᶠ i in (v : Filter κ), unitRows u (R i) a) :
    unitRows (nested v u) (diagonal R) a := by
  intro ε he
  exact nested_eventually.mpr (h.mono fun _ hi => hi ε he)

theorem diagonal_basic (h : ∀ᶠ i in (v : Filter κ), Basic u (R i) a c) :
    Basic (nested v u) (diagonal R) a c :=
  ⟨nested_eventually.mpr (h.mono fun _ hi => hi.pos), diagonal_unit (h.mono fun _ hi => hi.unit),
   nested_eventually.mpr (h.mono fun _ hi => hi.ordered)⟩

theorem diagonal_upper (h : ∀ᶠ i in (v : Filter κ), UpperRanks u (R i) a c b τ A) :
    UpperRanks (nested v u) (diagonal R) a c b τ A := by
  intro n f hc hp ε he
  exact nested_eventually.mpr (h.mono fun _ hi => hi n f hc hp ε he)

theorem poly_mean_quad (n : ℕ) (g : Parts → ℝ) (x : ℝ) :
    dual n (quadMain x) g = x * dual n (quadMain 1) g := by
  unfold dual
  rw [← integral_const_mul]
  congr 1
  funext t
  unfold quadMain
  ring

theorem poly_mean_cube (n : ℕ) (g : Parts → ℝ) (x : ℝ) :
    dual n (cubeMain x) g = x * dual n (cubeMain 1) g := by
  unfold dual
  rw [← integral_const_mul]
  congr 1
  funext t
  unfold cubeMain
  ring

theorem change_center {x y z K ε : ℝ} (hx : |x-y| ≤ K + ε/2)
    (hy : dist y z < ε/2) : |x-z| ≤ K+ε := by
  rw [Real.dist_eq] at hy
  exact (abs_sub_le x y z).trans (by linarith)

theorem diagonal_poly {L : ℝ} (hl : Tendsto M v (𝓝 L))
    (h : ∀ᶠ i in (v : Filter κ), PolynomialRows u (R i) a c b τ (M i) A) :
    PolynomialRows (nested v u) (diagonal R) a c b τ L A := by
  intro n f hc hp hg ε he
  have h₂ : Tendsto (fun i => dual n (quadMain (M i)) f) v
      (𝓝 (dual n (quadMain L) f)) := by
    simp only [poly_mean_quad n f (M _),poly_mean_quad n f L]
    exact hl.mul_const _
  have h₃ : Tendsto (fun i => dual n (cubeMain (M i)) f) v
      (𝓝 (dual n (cubeMain L) f)) := by
    simp only [poly_mean_cube n f (M _),poly_mean_cube n f L]
    exact hl.mul_const _
  apply nested_eventually.mpr
  filter_upwards [h,Metric.tendsto_nhds.mp h₂ _ (half_pos he),
    Metric.tendsto_nhds.mp h₃ _ (half_pos he)] with i hi hm hn
  filter_upwards [hi n f hc hp hg (ε/2) (half_pos he)] with j hj
  exact ⟨change_center hj.1 hm,change_center hj.2 hn⟩

theorem diagonal_fixed (h : ∀ᶠ i in (v : Filter κ), Fixed u (R i) a c b τ (M i) A) :
    Fixed (nested v u) (diagonal R) a c b τ (limUnder (v : Filter κ) M) A := by
  have hl := bounded_real (u:=v) (f:=M) ⟨A/b,h.mono fun i hi => by
    rw [abs_of_nonneg hi.main.1]
    exact hi.main.2⟩
  exact ⟨⟨ge_of_tendsto hl (h.mono fun _ hi => hi.main.1),
      le_of_tendsto hl (h.mono fun _ hi => hi.main.2)⟩,
    diagonal_upper (h.mono fun _ hi => hi.upper),diagonal_poly hl (h.mono fun _ hi => hi.poly)⟩

#print axioms diagonal_fixed
end EHReflect.Resolution
