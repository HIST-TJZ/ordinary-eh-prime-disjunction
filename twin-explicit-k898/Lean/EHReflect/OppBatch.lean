import EHReflect.OppCharge

/-! Use the flipped progression discrepancy with the same paired model and its same diagonal prices. -/
noncomputable section
namespace EHReflect.Arithmetic.Batch
open Short Limit Finset Filter Topology MeasureTheory Moments
open scoped ContDiff

theorem paired_flipped (J : Batch) (s : Bool) (f : Parts → ℝ) (R : Parts → Lane)
    (o : Mode) (X k : ℕ) :
    (J.pairedTest s f R).flipObserved o X k J.K =
      o.flipCharge X k (J.outcome s f R (Real.log X)) := by
  change o.flipCharge X k ((J.pairedTest s f R).residual (Real.log X) J.K) = _
  apply congrArg (o.flipCharge X k)
  funext x T Z
  exact residual_eq _ _ _ _ _ _ _ _

def flipIncome (J : Batch) (s : Bool) (f : Parts → ℝ) (b : ℝ) (o : Mode) (X k : ℕ) :=
  o.flipCharge X k (J.outcome s f (fun _ => shield b) (Real.log X))

variable {X k : ℕ} {δ M w E D b C : ℝ} {J : Batch} {o : Mode} {f : Parts → ℝ}

theorem Ready.flipIncome_le (h : J.Ready X M w E) (hr : Stage o X δ)
    (hC : ShieldBound C) (hb : Sized X b) (hf : PrefixBound f k D)
    (hw : ∀ x : Parts, x.length = k → inBox x → f x ≠ 0 →
      x.sum+w+2*b ≤ 1-o.loss-δ) (s : Bool) :
    J.flipIncome s f b o X k ≤ o.ratio X * (E * (C/b * probe X k f)) +
      D*M * Test.totalError δ k X := by
  let R := fun _ : Parts => shield b
  have hh := hr.base.window
  have ht : (J.pairedTest s f R).ShortTest o X k J.K δ (D*M) :=
    h.pair hh.log_pos hf.pos (fun x hx hx' he =>
      ⟨2*b,shield_ctrl hb.pos,hf.bound x hx hx',hw x hx hx' he⟩) s
  have he := sub_le_iff_le_add'.mp (abs_le.mp (ht.flip_estimate hr)).2
  rw [paired_flipped,paired_value] at he
  refine he.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (hr.allowed.ratio_nn _)) _)
  obtain ⟨h₀,h₁⟩ := hC.bound hh hb
  have hp : probe X k (fun x => f x * Test.norm X (R x)) ≤ C/b * probe X k f := by
    apply probe_upper hh.log_pos
    intro x _ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h₁ (hf.nonneg _)
  exact mul_le_mul h.upper hp (probe_nn (fun x => mul_nonneg (hf.nonneg x) h₀) _ _)
    h.amount_nn

theorem flip_weighted_first (J : Batch) (f : Parts → ℝ) (b : ℝ) (o : Mode) (X k : ℕ) :
    J.flipIncome true f b o X k =
    o.flipCharge X k (fun x T Z => f x * (J.read (Real.log X) T * shieldAt X b Z)) := rfl


#print axioms paired_flipped
#print axioms Ready.flipIncome_le
#print axioms flip_weighted_first
end EHReflect.Arithmetic.Batch
