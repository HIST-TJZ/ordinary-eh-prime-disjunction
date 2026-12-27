import EHReflect.ShortKernel
import EHReflect.SmoothCosts

/-! Smoothness control for the finite quadrature remainder. -/
noncomputable section
namespace EHReflect
open Set
namespace SmoothCost

variable {B : ℝ} {k : ℕ} {F : ℝ → ℝ}

theorem d (h : SmoothCost (k+1) B F) (x : ℝ) : HasDerivAt F (deriv F x) x := by
  obtain ⟨g,hg,_⟩ := h.2
  rw [(hg x).deriv]
  exact hg x

theorem down (h : SmoothCost (k+1) B F) : SmoothCost k B (deriv F) := by
  obtain ⟨g,hg,hg'⟩ := h.2
  rwa [show deriv F = g from funext fun x => (hg x).deriv]

theorem shorten (h : SmoothCost (k+1) B F) : SmoothCost k B F := by
  induction k generalizing F with
  | zero => exact ⟨h.cont,h.bound⟩
  | succ k ih => exact ⟨h.bound,deriv F,h.d,ih h.down⟩

theorem translated (h : SmoothCost k B F) {y : ℝ} (hy : 0 ≤ y) :
    SmoothCost k B (fun x => F (x+y)) := by
  induction k generalizing F with
  | zero => exact ⟨h.cont.comp (continuous_id'.add continuous_const),
      fun _ hx => h.bound _ (add_nonneg hx hy)⟩
  | succ k ih =>
    exact ⟨fun _ hx => h.bound _ (add_nonneg hx hy),fun x => deriv F (x+y),
      fun x => (h.d _).comp_add_const x y,ih h.down⟩

theorem slope (h : SmoothCost (k+1) B F) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |F b - F a| ≤ B * (b-a) := by
  rcases hab.eq_or_lt with rfl|hl
  · simp
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F (deriv F) hl h.cont.continuousOn
    (fun y _ => h.d y)
  have hh := h.down.bound x (ha.trans hx.1.le)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hl),div_le_iff₀ (sub_pos.mpr hl)] at hh
  exact hh

end SmoothCost

namespace Short
variable {F : ℝ → ℝ} {B : ℝ} {k : ℕ}

theorem Ends.down (hF : Ends F) (h : SmoothCost (k+1) B F) : Ends (deriv F) := by
  intro x hx
  have hd := (h.d x).hasDerivWithinAt (s:=Set.Ici (1:ℝ))
  have hz : HasDerivWithinAt F 0 (Set.Ici 1) x :=
    (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr (fun y hy => hF y hy) (hF x hx)
  exact (hd.derivWithin (uniqueDiffOn_Ici _ _ hx)).symm.trans
    (hz.derivWithin (uniqueDiffOn_Ici _ _ hx))

theorem Ends.translated (hF : Ends F) {y : ℝ} (hy : 0 ≤ y) : Ends (fun x => F (x+y)) :=
  fun _ hx => hF _ (hx.trans (le_add_of_nonneg_right hy))

#print axioms Ends.down
#print axioms SmoothCost.slope
end Short
end EHReflect
