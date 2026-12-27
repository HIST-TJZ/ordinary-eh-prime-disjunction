import EHReflect.BalanceFlat

/-! Sum the improved defects before telescoping the adjacent-cut identity. -/
noncomputable section
namespace EHReflect.Moments.Balanced
open MeasureTheory Filter Set Topology Finset Cuts

variable {n : ℕ} {f : Parts → ℝ} {C b D s d : ℝ} {z : Parts} {w : ℝ → ℝ}

theorem increment (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hD : 0 ≤ D) (hw : Rise w) (hn : 0 < n) :
    |average (n+1) (scaled f s z) w - average n (scaled f s z) w| ≤ 4*(D/s) := by
  rw [difference (h.base.all hf) (scaled_tail ht s z) hw hn]
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs := h.base.pos
  refine (bound hn hw (sum_defects h ht n)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ D/s)]

theorem tower (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hD : 0 ≤ D) (hw : Rise w) (hn : 0 < n) :
    |average 1 (scaled f s z) w - average n (scaled f s z) w| ≤ 4*(D/s)*n := by
  have hs := h.base.pos
  induction n,hn using Nat.le_induction with
  | base => rw [sub_self,abs_zero];positivity
  | succ n hn ih =>
    have he := increment h hf ht hD hw hn
    rw [abs_sub_comm] at he
    apply (abs_sub_le _ (average n (scaled f s z) w) _).trans
    rw [Nat.cast_succ]
    exact (add_le_add ih he).trans_eq (by ring)

def cost (n : ℕ) (C D d : ℝ) := 2*C/n + 4*(D/d)*n

theorem nonneg (n : ℕ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hd : 0 < d) :
    0 ≤ cost n C D d := by unfold cost;positivity

theorem skew (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hD : 0 ≤ D) (hd : 0 < d) (hs : d ≤ s) (hw : Rise w) (hn : 0 < n) :
    |∫ x in (0:ℝ)..1, w x * pairSkew (scaled f s z) x| ≤ cost n C D d := by
  have hu := tower h hf ht hD hw hn
  rw [← base (h.base.all hf) hw]
  have hl := bound hn hw (h.base.scale_bound n)
  have hh := abs_sub_le (average 1 (scaled f s z) w) (average n (scaled f s z) w) 0
  rw [sub_zero,sub_zero] at hh
  have hv := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hD hd hs) (Nat.cast_nonneg (α:=ℝ) n)
  unfold cost
  linarith only [hu,hl,hh,hv]

#print axioms increment
#print axioms tower
#print axioms skew
end EHReflect.Moments.Balanced
