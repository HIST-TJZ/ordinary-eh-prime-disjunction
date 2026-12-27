import EHReflect.BalanceMixed

/-! The new mixed bound survives freezing any prefix and dilation to the unit simplex. -/
noncomputable section
namespace EHReflect.Moments.Balanced
open MeasureTheory Filter Set Topology Finset Cuts

structure Flat (f : Parts → ℝ) (b C D s : ℝ) (z : Parts) : Prop where
  base : Strong f b C s z
  large : C*b ≤ D
  other : ∀ n, ∀ᵐ t ∂simplex (n+1) s, |side f (t++z)| ≤ D

variable {f : Parts → ℝ} {b C D s : ℝ} {n : ℕ} {z : Parts}

theorem initial (hf : AllTests f) (hs : SymmetricTest f) (hb : 0 < b) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*b)) (hn : 1 ≤ 2^n*b) :
    Flat (error f) b C (cap C b (n+n)) 1 [] := by
  refine ⟨strong_empty hf hs hb hC he hd,?_,fun k => ?_⟩
  · exact (show C*b ≤ 2*C*b by linarith only [mul_nonneg hC hb.le]).trans (increase hC hb _)
  · simpa only [List.append_nil] using mixed hf hs hb hC he hd hn k

theorem Flat.child (h : Flat f b C D s z) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 s), Flat f b C D (s-x) (x::z) := by
  have hh : ∀ᵐ x ∂volume.restrict (Ioo 0 s), ∀ n, ∀ᵐ t ∂simplex (n+1) (s-x),
      |side f (t++x::z)| ≤ D := by
    rw [ae_all_iff]
    intro n
    have he := simplex_last_ae (P:=fun t => |side f (t++z)| ≤ D)
      h.base.pos.le h.base.le (h.other (n+1))
    simp only [List.append_assoc,List.singleton_append] at he
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl h.base.le) he
  filter_upwards [h.base.child,hh] with x hx ht
  exact ⟨hx,h.large,ht⟩

theorem Flat.scaled (h : Flat f b C D s z) :
    AlmostTwo (fun t => |side (Moments.scaled f s z) t| ≤ D/s) := by
  intro k
  have hp := h.base.pos
  filter_upwards [scale_ae (P:=fun t => |side f (t++z)| ≤ D) hp h.base.le (h.other k),
    first_pair_good k] with t ht hh
  rw [← side_scaled t hh.1,abs_mul,abs_of_pos hp] at ht
  rw [le_div_iff₀ hp,mul_comm]
  exact ht

theorem Flat.splits (h : Flat f b C D s z) (ht : TailSym f) :
    Pointwise (Moments.scaled f s z) (D/s) := by
  intro k i hi
  cases i with
  | zero =>
    filter_upwards [h.base.scaled_head k] with t hl
    rw [← mul_div_assoc] at hl
    exact hl.trans (div_le_div_of_nonneg_right h.large h.base.pos.le)
  | succ i =>
    cases k with
    | zero => omega
    | succ r =>
      filter_upwards [ae_hold (show i ≤ r by omega) zero_le_one le_rfl (h.scaled r),
        simplex_ae (r+1) 1] with t hl hg
      rw [held_side (scaled_tail ht s z) (show i+1 < t.length by omega)] at hl
      exact hl

theorem sum_defects (h : Flat f b C D s z) (ht : TailSym f) (n : ℕ) :
    ∀ᵐ t ∂simplex n 1, |liftSum n (scaled f s z) t - scaled f s z t| ≤
      ((n:ℝ)+1)*(D/s) := by
  have hi : ∀ᵐ t ∂simplex n 1, ∀ i ∈ range (n+1),
      |defect i (scaled f s z) t| ≤ D/s :=
    (eventually_all_finset _).mpr fun i hi => h.splits ht n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  filter_upwards [hi,simplex_ae n 1] with t hh hl
  rw [lift_error hl.1 hl.2.2]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hh).trans_eq (by simp))

#print axioms initial
#print axioms Flat.child
#print axioms Flat.scaled
#print axioms Flat.splits
#print axioms sum_defects
end EHReflect.Moments.Balanced
