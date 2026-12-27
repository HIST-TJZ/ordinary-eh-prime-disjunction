import EHReflect.ProbeLimit
import EHReflect.OpenPowers

/-! Move the last simplex coordinate to the head. Tests that vanish
at nonpositive residuals extend to the entire prefix cube. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short MeasureTheory Filter Topology Limit Moments

theorem topUp_cont : Continuous topUp :=
  List.continuous_cons.comp ((continuous_const.sub List.continuous_sum).prodMk continuous_id)

@[simp] theorem top_first (x : Parts) : firstVal (topUp x) = 1-x.sum := rfl

theorem bring_finish {k : ℕ} {l : Parts} (h : l.length = k) :
    bring k (finish 1 l) = topUp l := by
  have hh (n : ℕ) (x : Parts) (y : ℝ) (hx : x.length = n) :
      (x++[y]).getD n 0 = y ∧ skipAt n (x++[y]) = x := by
    induction x generalizing n with
    | nil => cases n <;> simp_all [skipAt]
    | cons a x ih =>
      cases n with
      | zero => simp at hx
      | succ n =>
        have he := ih n (by simpa using hx)
        simp only [List.cons_append,List.getD_cons_succ,skip_next,he.1,he.2,and_self]
  rw [bring,finish,(hh k l (1-l.sum) h).1,(hh k l (1-l.sum) h).2]
  rfl

def OnFace (f : Parts → ℝ) := ∀ t, firstVal t ≤ 0 → f t = 0

variable {f : Parts → ℝ}

theorem top_integral (k : ℕ) (hf : Continuous f) (h₀ : OnFace f) :
    (∫ l, f (topUp l) ∂cube k) = ∫ l, f l ∂simplex k 1 := by
  rw [← bring_ok (le_refl k) 1 zero_le_one le_rfl f (continuous_STest hf _),
    simplex_int k 1 (f:=fun t => f (bring k t)) (hf.measurable.comp (bring_meas k))]
  apply integral_congr_ae
  filter_upwards [cube_ae k] with l hl
  by_cases h : l ∈ before 1
  · rw [Set.indicator_of_mem h,bring_finish hl.1]
  · rw [Set.indicator_of_not_mem h]
    exact h₀ _ (by rw [top_first]; exact sub_nonpos.mpr (not_lt.mp h))

theorem top_limit (he : OrdinaryEH) (k : ℕ) (hf : Continuous f) (h₀ : OnFace f) :
    Tendsto (fun X => probe X k (fun l => f (topUp l))) atTop
      (𝓝 (∫ l, f l ∂simplex k 1)) := by
  rw [← top_integral k hf h₀]
  exact probe_limit he k (hf.comp topUp_cont)

#print axioms top_limit
end EHReflect.Arithmetic
