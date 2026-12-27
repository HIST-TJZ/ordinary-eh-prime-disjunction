import EHReflect.MarginStrip

/-! The saved final strips absorb the local loss and contract the remaining excess. -/
noncomputable section
namespace EHReflect.Resolution.Margin
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

open Moments Moments.Balanced

variable {b s C D d : ℝ} {f : Parts → ℝ} {z : Parts}

variable {t A E : ℝ}

theorem contract (hf : AllTests f) (ht : TailSym f)
    (hA : Local f b C D t A) (hE : Local f b C D (2*t) (A+4*D+E))
    (hb : 0 < b) (hb' : b ≤ 1) (hD : 0 ≤ D) (hbt : b ≤ t) (he : 0 ≤ E) :
    Local f b C D (2*t) (A+4*D+E*(1-b)) := by
  intro s z d h hd hs hx
  by_cases hl : min d (s-d) ≤ t
  · exact (hA h hd hs hl).trans (by linarith only [hD,mul_nonneg he (sub_nonneg.mpr hb')])
  let y := min d (s-d)
  have hy : b ≤ y := hbt.trans (le_of_not_ge hl)
  have hl' : y/2 ≤ t := by unfold y; linarith only [hx]
  have hn : 0 ≤ y/2 := by linarith only [hb,hy]
  have h₁ : y/2 ≤ s-d := (half_le_self (hb.le.trans hy)).trans (min_le_right _ _)
  have h₂ : y/2 ≤ s-(s-d) := by
    rw [sub_sub_cancel]
    exact (half_le_self (hb.le.trans hy)).trans (min_le_left _ _)
  have hx' : min (s-d) (s-(s-d)) ≤ 2*t := by rw [sub_sub_cancel,min_comm];exact hx
  have hu := child_bound h hf hd hs hx hn hl' h₁ hE hA
  have hv := child_bound h hf (sub_nonneg.mpr hs) (sub_le_self _ hd) hx' hn hl' h₂ hE hA
  have hr := minimum h hf ht hd hs
  have hz : s*b ≤ y := (mul_le_of_le_one_left hb.le h.base.le).trans hy
  have hm := mul_le_mul_of_nonneg_left hz he
  change s * |Fold.parent f s z d| ≤ 4*D*y + _ + _ at hr
  apply le_of_mul_le_mul_left _ h.base.pos
  linarith only [hu,hv,hr,hm]

theorem advance (hf : AllTests f) (ht : TailSym f) (hA : Local f b C D t A)
    (hb : 0 < b) (hb' : b ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (hbt : b ≤ t) (ha : 0 ≤ A) :
    Local f b C D (2*t) (A+4*D) := by
  have hi (j : ℕ) : Local f b C D (2*t) (A+4*D+2*C*(1-b)^j) := by
    induction j with
    | zero =>
      intro s z d h hd hs _
      rw [pow_zero,mul_one]
      exact (Fold.initial h hf hC hd hs).trans
        ((mul_le_of_le_one_right (by positivity) h.base.le).trans
          (le_add_of_nonneg_left (by positivity)))
    | succ j ih =>
      rw [pow_succ,← mul_assoc]
      exact contract hf ht hA ih hb hb' hD hbt
        (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hb') _))
  have hv : Tendsto (fun j : ℕ => A+4*D+2*C*(1-b)^j) atTop (𝓝 (A+4*D)) := by
    have hm := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hb') (sub_lt_self _ hb)
    simpa only [mul_zero,add_zero] using (hm.const_mul (2*C)).const_add (A+4*D)
  intro s z d h hd hs hx
  exact ge_of_tendsto hv (Eventually.of_forall fun j => hi j h hd hs hx)

#print axioms contract
#print axioms advance

end EHReflect.Resolution.Margin
