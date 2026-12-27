import EHReflect.Reference
import EHReflect.VagueTail

/-! Upper estimates need only be provided for nonnegative continuous
tests on one column. No joint distribution is assumed. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Four CompactlySupported

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair}
    {a c : Pair → Parts} {P : ℝ} {μ : Measure Pair}

instance interiorSecond : SecondCountableTopology Interior :=
  IsEmbedding.subtypeVal.secondCountableTopology
instance interiorBorel : BorelSpace Interior := Subtype.borelSpace {l : Parts | posList l}

def region (a c : Pair → Parts) (p : ℕ × ℕ) :=
  {w | low p.1 < least (a w) ∧ low p.2 < least (c w)}

theorem region_open (ha : Continuous a) (hc : Continuous c) (p : ℕ × ℕ) :
    IsOpen (region a c p) :=
  (isOpen_lt continuous_const (least_cont.comp ha)).inter
    (isOpen_lt continuous_const (least_cont.comp hc))

theorem region_cover {K : Set Pair} (hK : IsCompact K) :
    ∃ n, K ⊆ region first last (n,n) := by
  obtain ⟨t,ht,_,h⟩ := compact_floor hK
  obtain ⟨n,hn⟩ := (dy_zero.eventually (gt_mem_nhds ht)).exists
  exact ⟨n,fun w hw => lt_min_iff.mp (((low_dy n).trans_lt hn).trans (h w hw))⟩

theorem compact_STest (f : C_c(Parts,ℝ)) (k : ℕ) : STest k f := by
  obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  exact ⟨f.continuous.measurable,|C|,abs_nonneg _,fun l _ _ => by
    simpa only [Real.norm_eq_abs] using (hC l).trans (le_abs_self C)⟩

def OpenRows (u : Ultrafilter ι) (R : ι → Row β Pair) (a c : Pair → Parts) (P : ℝ) : Prop :=
  ∀ p : ℕ × ℕ, ∃ m : ℕ, ∀ f : Parts → ℝ, Continuous f → (∀ k, STest k f) →
    (∀ x, 0 ≤ f x) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in (u : Filter ι), (R i).eval ((region a c p).indicator (f ∘ a)) ≤
      P / dy p.2 * rankTotal m (low p.1/2) 1 rankFactor f + ε

theorem OpenRows.limit (hr : OpenRows u R first last P)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos) :
    ∃ μ : Measure Pair, μ.Regular ∧ Vague u (fun i => (R i).eval) μ := by
  refine Row.limit u R hp ?_
  intro K hK
  obtain ⟨n,hn⟩ := region_cover hK
  obtain ⟨m,hm⟩ := hr (n,n)
  have h := hm (fun _ => 1) continuous_const (fun k => STest.const k 1)
    (fun _ => zero_le_one) 1 one_pos
  exact ⟨_,(hp.and h).mono fun _ hi => (Row.mass_mono hi.1 hn).trans hi.2⟩

theorem tendsto_upper {α : Type*} {L : Filter α} [L.NeBot] {f : α → ℝ} {x y : ℝ}
    (hx : Tendsto f L (𝓝 x)) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, f i ≤ y+ε) :
    x ≤ y := by
  by_contra! h'
  have := le_of_tendsto hx (h ((x-y)/2) (by linarith))
  linarith

theorem OpenRows.map [μ.Regular] (hr : OpenRows u R a c P)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (hv : Vague u (fun i => (R i).eval) μ) (ha : Continuous a) (hc : Continuous c)
    (hP : 0 ≤ P) (p : ℕ × ℕ) :
    ∃ m, (μ.restrict (region a c p)).map a ≤ reference m (P / dy p.2) (low p.1/2) := by
  obtain ⟨m,hm⟩ := hr p
  have h₀ := div_nonneg hP (dy_pos p.2).le
  have h₁ := half_pos (low_pos p.1)
  haveI := ref_finite h₀ h₁ m
  refine ⟨m,projection_le ha (region_open ha hc p) ?_⟩
  intro f g hf _ hg hz
  rw [ref_eval h₀ h₁ m (compact_STest f)]
  apply tendsto_upper (hv g)
  intro ε hε
  filter_upwards [hp,hm f f.continuous (compact_STest f) hf ε hε] with i hi he
  apply le_trans _ he
  apply Row.mono hi
  intro b _
  by_cases hx : (R i).point b ∈ region a c p
  · rw [indicator_of_mem hx]
    exact hg _
  · rw [indicator_of_not_mem hx,hz _ hx]

#print axioms OpenRows.limit
#print axioms OpenRows.map
end EHReflect.Limit
