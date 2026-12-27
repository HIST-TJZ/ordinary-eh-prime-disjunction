import EHReflect.SimplexExchange

/-! Size-weighted marking of one coordinate. This pays for the ordering factorial. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter

def SymmetricTest (f : Parts → ℝ) := ∀ l k, l.Perm k → f l = f k

theorem SymmetricTest.cons {f : Parts → ℝ} (h : SymmetricTest f) (x : ℝ) :
    SymmetricTest (fun l => f (x::l)) := fun _ _ he => h _ _ (he.cons x)

def mark (i : ℕ) (f : Parts → ℝ) (l : Parts) : ℝ := (l.getD i 0) * f l

theorem STest.mark_test {f : Parts → ℝ} {k : ℕ} (hf : STest k f) (i : ℕ) :
    STest k (mark i f) := (STest.coord k i).mul hf

theorem SymmetricTest.mark_eq {f : Parts → ℝ} (h : SymmetricTest f)
    {n : ℕ} (hf : STest (n+2) f) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∫ l, mark 1 f l ∂simplex (n+1) s) =
    ∫ l, mark 0 f l ∂simplex (n+1) s := by
  refine (hf.mark_test 1).exchange (hf.mark_test 0) ?_ hs hs'
  intro x y l
  simp only [mark,List.getD_cons_succ,List.getD_cons_zero]
  rw [h _ _ (List.Perm.swap y x l)]

theorem residual_mark_zero (n : ℕ) (s x : ℝ) (f : Parts → ℝ) :
    residual n s (mark 0 f) x = x * residual n s f x := by
  simp only [residual,mark,List.getD_cons_zero,integral_const_mul]

theorem residual_mark_one (n : ℕ) (s x : ℝ) (f : Parts → ℝ) :
    residual n s (mark 1 f) x = ∫ l, mark 0 (fun t => f (x::t)) l ∂simplex n (s-x) := by
  simp only [residual,mark,List.getD_cons_succ]

theorem size_mark {f : Parts → ℝ} (h : SymmetricTest f)
    {n : ℕ} (hf : STest (n+1) f) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    s * (∫ l, f l ∂simplex n s) = ((n:ℝ)+1) * (∫ l, mark 0 f l ∂simplex n s) := by
  induction n generalizing s f with
  | zero =>
    rcases hs.eq_or_lt with hz|hp
    · simp [simplex_void 0 hz.ge]
    · simp [simplex_atom hp,mark]
  | succ n ih =>
    have h₁ := (hf.mark_test 0).split_int hs hs'
    have h₂ := (hf.mark_test 1).split_int hs hs'
    have substep : s * (∫ l, f l ∂simplex (n+1) s) =
        (∫ l, mark 0 f l ∂simplex (n+1) s) +
        ((n:ℝ)+1) * (∫ l, mark 1 f l ∂simplex (n+1) s) := by
      rw [hf.split hs hs',(hf.mark_test 0).split hs hs',(hf.mark_test 1).split hs hs',
        ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add h₁ (h₂.const_mul _)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hs] at hx
      have h₃ := ih (h.cons x) (hf.cons ⟨hx.1,hx.2.trans hs'⟩)
        (sub_nonneg.mpr hx.2) (by linarith [hx.1])
      dsimp only
      rw [residual_mark_zero,residual_mark_one,← h₃]
      unfold residual
      ring
    rw [substep,h.mark_eq hf hs hs',Nat.cast_succ]
    ring

theorem size_mark_slice {f : Parts → ℝ} (h : SymmetricTest f)
    {n : ℕ} (hf : STest (n+2) f) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    s * (∫ l, f l ∂simplex (n+1) s) =
    ((n:ℝ)+2) * ∫ x in (0:ℝ)..s, x * residual n s f x := by
  rw [size_mark h hf hs hs',(hf.mark_test 0).split hs hs',Nat.cast_succ]
  simp_rw [residual_mark_zero]
  ring

#print axioms size_mark
#print axioms size_mark_slice
end EHReflect
