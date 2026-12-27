import EHReflect.SideAE

/-! Convert the two marked estimates to a simultaneous estimate on every slot. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

theorem side_good {f : Parts → ℝ} {C b : ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*b)) :
    AlmostTwo (fun t => (2 ≤ t.length ∧ inBox t ∧ 0 < firstVal t ∧ 0 < secondVal t) ∧
      |side (error f) t| ≤ 2*C*firstVal t ∧ |cross (side (error f)) t| ≤ 2*(C*secondVal t)*b) := by
  intro n
  filter_upwards [first_pair_good n,side_start hf hs he n,side_residual hf hs hd n] with t h h₁ h₂
  exact ⟨h,h₁,h₂⟩

theorem side_transfer {f : Parts → ℝ} {C b : ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (hb : 0 < b) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*b)) :
    AlmostTwo (fun t => |side (error f) t| ≤ 4*(C*secondVal t)*√(b/secondVal t)) := by
  obtain ⟨G,hG,hg,hnext⟩ := (side_good hf hs he hd).stable
  intro n
  filter_upwards [hG n] with t ht
  let x := secondVal t
  have hx : 0 < x := (hg t ht).1.2.2.2
  let valid := fun l => G l ∧ secondVal l = x
  let R := fun l => |side (error f) l|
  let moveChild := fun l u => after u l
  have h₁ : ∀ l, valid l → R l ≤ 2*(C*x)*firstVal l/x := by
    intro l hl
    exact (hg l hl.1).2.1.trans_eq (by field_simp; ring)
  have h₂ : ∀ l, valid l → ∀ᵐ u ∂volume.restrict (Ioc 0 (firstVal l)),
      valid (moveChild l u) ∧ firstVal (moveChild l u) = u := by
    intro l hl
    filter_upwards [hnext l hl.1] with u hu
    exact ⟨⟨hu,(after_simple u l).2.trans hl.2⟩,(after_simple u l).1⟩
  have h₃ : ∀ l, valid l → IntervalIntegrable (fun u => R (moveChild l u)) volume 0 (firstVal l) := by
    intro l hl
    obtain ⟨hL,hB,_⟩ := (hg l hl.1).1
    exact side_after_int hf.error_all hL hB
  have h₄ : ∀ l, valid l → firstVal l * R l ≤ 2*(C*x)*b + ∫ u in (0:ℝ)..firstVal l, R (moveChild l u) := by
    intro l hl
    have h := (hg l hl.1).2.2
    rw [hl.2] at h
    exact side_recurrence (hg l hl.1).1.2.2.1.le h
  exact transfer_at_unmarked valid firstVal R moveChild hx hb (mul_nonneg hC hx.le) h₁ h₂ h₃ h₄ t ⟨ht,rfl⟩

theorem side_bound_sqrt {C b x : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hx : 0 < x) (hx' : x ≤ 1) :
    4*(C*x)*√(b/x) ≤ 4*C*√b := by
  rw [Real.sqrt_div hb.le]
  have h := Real.sqrt_pos.mpr hx
  have hu : x ≤ √x := by nlinarith [Real.sq_sqrt hx.le]
  rw [← mul_div_assoc,div_le_iff₀ h]
  exact (show 4*(C*x)*√b = (4*C*√b)*x by ring).trans_le
    (mul_le_mul_of_nonneg_left hu (by positivity))

#print axioms side_transfer
end EHReflect.Moments
