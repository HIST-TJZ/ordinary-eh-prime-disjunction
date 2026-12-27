import EHReflect.SideTransfer

/-! Explicit bulk estimate available at every fixed rank. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

theorem held_side {f : Parts → ℝ} (hf : TailSym f) {t : Parts} {i : ℕ}
    (hi : i+1 < t.length) : side f (hold i t) = defect (i+1) f t := by
  cases t with
  | nil => simp at hi
  | cons y l =>
    rw [hold_cons]
    have hh := bring_error (hf y) (show i < l.length by simpa using hi)
    simpa only [side,error,defect,branch_cons,mark,List.getD_cons_succ] using hh

theorem all_splits {f : Parts → ℝ} {C b : ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (hb : 0 < b) (hb' : b ≤ 1) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*b)) :
    Pointwise (error f) (4*C*√b) := by
  have hh : AlmostTwo (fun t => |side (error f) t| ≤ 4*C*√b) := by
    intro n
    filter_upwards [side_transfer hf hs hb hC he hd n,first_pair_good n] with t ht hh
    exact ht.trans (side_bound_sqrt hb hC hh.2.2.2 (hh.2.1.coord 1).2)
  intro k i hi
  cases i with
  | zero =>
    filter_upwards [hd k] with t ht
    have hp : b ≤ √b := by nlinarith [Real.sqrt_pos.mpr hb,Real.sq_sqrt hb.le]
    exact ht.trans (by nlinarith [mul_le_mul_of_nonneg_left hp hC])
  | succ i =>
    cases k with
    | zero => omega
    | succ n =>
      filter_upwards [ae_hold (show i ≤ n by omega) zero_le_one le_rfl (hh n),
        simplex_ae (n+1) 1] with t ht h
      rw [held_side (error_tail hs) (show i+1 < t.length by omega)] at ht
      exact ht

theorem interior_explicit {f : Parts → ℝ} {C b : ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (hb : 0 < b) (hb' : b ≤ 1) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*b))
    {w : Word} (hw : 0 < w.length) (hp : 0 ∉ w) :
    |integralMom f w - f [1]| ≤ 16*(grade w:ℝ)^4*C*√b :=
  (integral_interior hf hs (by positivity) (all_splits hf hs hb hb' hC he hd) hw hp).trans_eq (by ring)

#print axioms all_splits
#print axioms interior_explicit
end EHReflect.Moments
