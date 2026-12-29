import EHReflect.K224FaceMass
namespace EHReflect.Moments
noncomputable section
open Filter MeasureTheory Finset

theorem centerF_perm {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {w v : Word} (h : w.Perm v) : centerF f w=centerF f v := by
  have he : face w=face v := by
    unfold face grade
    rw [h.length_eq,h.sum_eq,h.count_eq]
  unfold centerF
  rw [integralMom_perm hf hs h,he]

theorem centerE_perm {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (a : ℕ) {w v : Word} (h : w.Perm v) :
    centerE f (a::w)=centerE f (a::v) := by
  unfold centerE
  rw [integralMom_tail_perm hf.error_all (error_tail hs) a h]

theorem centerF_anchor (f : Parts→ℝ) : centerF f [0]=0 := by
  simp [centerF,face,grade]

theorem centerE_anchor (f : Parts→ℝ) : centerE f [0]=0 := by simp [centerE]

theorem centeredE_gap {f : Parts→ℝ} (hf : AllTests f) {head mixed : ℝ}
    (hh : 0≤head) (hm : 0≤mixed)
    (H : ∀ k i, i≤k → ∀ᵐ t ∂simplex k 1, |defect i (error f) t|≤ if i=0 then head else mixed)
    (l r : Word) (n : ℕ) :
    |splitGap (centerE f) l r n| ≤ coeff l r n * (if l.length=0 then head else mixed) := by
  rw [centerE_split]
  exact gap_bound_marked hf.error_all (by split_ifs <;> assumption) l r n (H _ _ (by omega))
#print axioms centerF_perm
#print axioms centerE_perm
#print axioms centeredE_gap
end
end EHReflect.Moments
