import EHReflect.CutsAggregate

/-! Telescope over all intermediate ranks. The terminal rank is free and no smoothness of the monotone test is required. -/
noncomputable section
namespace EHReflect.Moments.Cuts
open Filter Topology MeasureTheory Set Finset


variable {n : ℕ} {f : Parts → ℝ} {C b s : ℝ} {z : Parts} {w : ℝ → ℝ}

theorem root_rate {x : ℝ} (hx : 1 ≤ x) :
    √(x+1)/x ≤ 4 * (√(x+1)-√x) := by
  have hp := zero_lt_one.trans_le hx
  have hu := Real.sqrt_le_sqrt (show x ≤ x+1 by linarith)
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ (show 0 < √(x+1)+√x by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg (x+1))
  nlinarith only [hx,h₁,Real.sq_sqrt hp.le,Real.sq_sqrt (show 0 ≤ x+1 by positivity),
    congrArg (fun u : ℝ => x*u) (Real.sq_sqrt hp.le),
    congrArg (fun u : ℝ => x*u) (Real.sq_sqrt (show 0 ≤ x+1 by positivity))]

theorem increment (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hs : b ≤ s) (hC : 0 ≤ C) (hw : Rise w) (hn : 0 < n) :
    |average (n+1) (scaled f s z) w - average n (scaled f s z) w| ≤
      40*C*√(b/s)*(√((n:ℝ)+1)-√(n:ℝ)) := by
  rw [difference (h.all hf) (scaled_tail ht s z) hw hn]
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := bound hn hw (sum_errors h ht hb hs hC hn)
  refine hh.trans ?_
  convert mul_le_mul_of_nonneg_left (root_rate hx) (show 0 ≤ 10*C*√(b/s) by positivity)
    using 1 <;> ring

theorem tower (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hs : b ≤ s) (hC : 0 ≤ C) (hw : Rise w) (hn : 0 < n) :
    |average 1 (scaled f s z) w - average n (scaled f s z) w| ≤
      40*C*√(b/s)*√(n:ℝ) := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [sub_self,abs_zero]
    positivity
  | succ n hn ih =>
    have he := increment h hf ht hb hs hC hw hn
    rw [abs_sub_comm] at he
    apply (abs_sub_le _ (average n (scaled f s z) w) _).trans
    rw [Nat.cast_succ]
    exact (add_le_add ih he).trans_eq (by ring)

theorem skew_bound (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hs : b ≤ s) (hC : 0 ≤ C) (hw : Rise w) (hn : 0 < n) :
    |∫ x in (0:ℝ)..1, w x * pairSkew (scaled f s z) x| ≤
      2*C/n + 40*C*√(b/s)*√(n:ℝ) := by
  have hu := tower h hf ht hb hs hC hw hn
  rw [← base (h.all hf) hw]
  have hl := bound hn hw (h.scale_bound n)
  have hh := abs_sub_le (average 1 (scaled f s z) w) (average n (scaled f s z) w) 0
  rw [sub_zero,sub_zero] at hh
  linarith only [hu,hl,hh]

#print axioms root_rate
#print axioms increment
#print axioms tower
#print axioms skew_bound

end EHReflect.Moments.Cuts
