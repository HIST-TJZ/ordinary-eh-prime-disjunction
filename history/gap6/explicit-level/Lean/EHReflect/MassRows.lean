import EHReflect.Vague
import Mathlib.Analysis.Normed.Group.Bounded

/-! Positive finite rows. Local boundedness suffices; the full mass is
allowed to go to infinity along the sieve limit. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set CompactlySupported Finset

structure Row (β X : Type*) where
  tab : Finset β
  w : β → ℝ
  point : β → X

namespace Row
variable {β X Y ι : Type*}

def eval (r : Row β X) (f : X → ℝ) : ℝ := ∑ b ∈ r.tab, r.w b * f (r.point b)
def Pos (r : Row β X) : Prop := ∀ b ∈ r.tab, 0 ≤ r.w b
def mass (r : Row β X) (s : Set X) : ℝ := r.eval (s.indicator (fun _ => 1))

theorem add (r : Row β X) (f g : X → ℝ) : r.eval (f+g) = r.eval f + r.eval g := by
  simp only [eval, Pi.add_apply, mul_add, sum_add_distrib]

theorem smul (r : Row β X) (c : ℝ) (f : X → ℝ) : r.eval (c • f) = c * r.eval f := by
  simp only [eval, Pi.smul_apply, smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem nonneg {r : Row β X} (hr : r.Pos) {f : X → ℝ} (hf : 0 ≤ f) : 0 ≤ r.eval f :=
  sum_nonneg fun b hb => mul_nonneg (hr b hb) (hf _)

theorem mono {r : Row β X} (hr : r.Pos) {f g : X → ℝ}
    (h : ∀ b ∈ r.tab, f (r.point b) ≤ g (r.point b)) : r.eval f ≤ r.eval g :=
  sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (h b hb) (hr b hb)

theorem abs_le {r : Row β X} (hr : r.Pos) {f g : X → ℝ}
    (h : ∀ b ∈ r.tab, |f (r.point b)| ≤ g (r.point b)) : |r.eval f| ≤ r.eval g := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun b hb => ?_
  rw [abs_mul,abs_of_nonneg (hr b hb)]
  exact mul_le_mul_of_nonneg_left (h b hb) (hr b hb)

theorem abs_le_mass {r : Row β X} (hr : r.Pos) {s : Set X} {f : X → ℝ} {C : ℝ}
    (h : ∀ x, |f x| ≤ C) (hs : ∀ x ∉ s, f x = 0) : |r.eval f| ≤ C*r.mass s := by
  unfold mass
  rw [← smul]
  apply abs_le hr
  intro b _
  by_cases hx : r.point b ∈ s
  · simpa only [Pi.smul_apply,Set.indicator_of_mem hx,smul_eq_mul,mul_one] using h (r.point b)
  · simp [hs _ hx,hx]

theorem mass_mono {r : Row β X} (hr : r.Pos) {s t : Set X} (h : s ⊆ t) :
    r.mass s ≤ r.mass t := by
  apply mono hr
  intro b _
  by_cases hs : r.point b ∈ s
  · simp [hs,h hs]
  by_cases ht : r.point b ∈ t <;> simp [hs,ht]

variable [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]

theorem limit (u : Ultrafilter ι) (R : ι → Row β X)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (hb : ∀ K : Set X, IsCompact K → ∃ C, ∀ᶠ i in (u : Filter ι), (R i).mass K ≤ C) :
    ∃ μ : Measure X, μ.Regular ∧ Vague u (fun i => (R i).eval) μ := by
  refine vague_limit u _ (fun i => (R i).add) (fun i => (R i).smul)
    (hp.mono fun _ hi _ hf => nonneg hi hf) ?_
  intro f
  obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  obtain ⟨B,hB⟩ := hb (tsupport f) f.hasCompactSupport
  refine ⟨|C| * B,?_⟩
  filter_upwards [hp,hB] with i hi h
  refine le_trans (abs_le_mass hi (C:=|C|) (s:=tsupport f) ?_ ?_)
    (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  · intro x
    simpa only [Real.norm_eq_abs] using (hC x).trans (le_abs_self C)
  · intro x hx
    exact by_contra fun hn => hx (subset_tsupport _ hn)

#print axioms limit
end Row
end EHReflect.Limit
