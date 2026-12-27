import EHReflect.FoldSingle

/-! Pair a suffix with its reflected suffix. The full contribution of the unweighted child cancels. -/
noncomputable section
namespace EHReflect.Moments.Fold
open MeasureTheory Set Filter Topology Balanced

variable {b s C D d : ℝ} {f : Parts → ℝ} {z : Parts}

def parent (f : Parts → ℝ) (s : ℝ) (z : Parts) (d : ℝ) :=
  ∫ x in d..s, skew f s z x

def half (f : Parts → ℝ) (s : ℝ) (z : Parts) (d : ℝ) :=
  ∫ x in d..s, descended f s z x

theorem reflect (hf : AllTests f) (hz : inBox z) (hs : s ≤ 1)
    (hd : 0 ≤ d) (h : d ≤ s) :
    s * parent f s z d =
    (∫ x in d..s, weighted f s z x) + (∫ x in s-d..s, weighted f s z x)
     - (∫ x in (0:ℝ)..s, weighted f s z x) := by
  have h₀ := weightInt hf hz hs (le_refl 0) (hd.trans h)
  have h₁ := weightInt hf hz hs hd h
  have h₂ := restrict_start h₀ (le_refl 0) (sub_nonneg.mpr h) (sub_le_self _ hd)
  have h₃ := weightInt hf hz hs (sub_nonneg.mpr h) (sub_le_self _ hd)
  have h₄ : IntervalIntegrable (fun x => weighted f s z (s-x)) volume d s := by
    simpa only [sub_sub_cancel,sub_zero] using h₂.symm.comp_sub_left s
  have he := intervalIntegral.integral_comp_sub_left (a:=d) (b:=s) (weighted f s z) s
  rw [sub_self] at he
  have hx : (fun x => s * skew f s z x) =
    fun x => weighted f s z x - weighted f s z (s-x) := by
    funext x
    simp only [weighted,skew,sub_sub_cancel]
    ring
  rw [parent,← intervalIntegral.integral_const_mul,hx,intervalIntegral.integral_sub h₁ h₄,
    he,← intervalIntegral.integral_add_adjacent_intervals h₂ h₃]
  ring

theorem recurrence (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hd : 0 ≤ d) (hs : d ≤ s) :
    s * |parent f s z d| ≤ 4*D*s + |half f s z d| + |half f s z (s-d)| := by
  have h₀ := replace h hf ht (le_refl 0) h.base.pos.le
  rw [noBoundary hf h.base.box h.base.le h.base.pos.le,sub_zero,sub_zero] at h₀
  have h₁ := replace h hf ht hd hs
  have h₂ := replace h hf ht (sub_nonneg.mpr hs) (sub_le_self _ hd)
  have ho (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  rw [show s * |parent f s z d| = |s * parent f s z d| by
    rw [abs_mul,abs_of_pos h.base.pos]]
  rw [reflect hf h.base.box h.base.le hd hs]
  unfold half
  have hu := ho (∫ x in d..s, weighted f s z x) (∫ x in d..s, descended f s z x)
  have hv := ho (∫ x in s-d..s, weighted f s z x) (∫ x in s-d..s, descended f s z x)
  exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) h₀).trans
    (by linarith only [h₁,h₂,hu,hv]))

#print axioms reflect
#print axioms recurrence
end EHReflect.Moments.Fold
