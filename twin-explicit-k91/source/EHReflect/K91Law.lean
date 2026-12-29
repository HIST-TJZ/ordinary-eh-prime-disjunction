import EHReflect.K91Mass
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid

def Law91 (F : Word → ℝ) (l : Word) (k : ℕ) (p : Bool) : ℝ := parityLaw91 F l k k p

theorem Law_zero91 (F : Word → ℝ) (l : Word) (p : Bool) :
    Law91 F l 0 p = if p then 0 else F l := by
  cases p <;> norm_num [Law91,parityLaw91,rankLaw91,partitionWeight91,counts,Finset.sum_range_succ]

theorem Law_step91 (F : Word → ℝ) (hs : ∀ w v, w.Perm v → F w=F v)
    (l : Word) (k : ℕ) (hk : 0<k) (p : Bool) :
    (k:ℝ)*Law91 F l k p =
      ∑ j ∈ range k, q91 (j+1)*Law91 F (l++[j]) (k-1-j) (!p) := by
  unfold Law91
  have h := parityLaw_step91 F hs l (k-1) k (by omega) p
  rw [show k-1+1=k by omega] at h
  rw [h,sum_range_succ']
  simp only [q91_zero,zero_mul,add_zero]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show j+1-1=j by omega,show k-(j+1)=k-1-j by omega]
  rw [parityLaw_stable91 _ _ (by omega : k-1-j≤k-1)]

theorem Law_const91 (l : Word) (k : ℕ) (p : Bool) :
    Law91 (fun _=>1) l k p = ap91 k p := by
  induction k using Nat.strong_induction_on generalizing l p with
  | h k ih =>
    by_cases hk : k=0
    · subst k
      cases p <;> norm_num [Law_zero91,ap91]
    · have h := Law_step91 (fun _=>1) (fun _ _ _ => rfl) l k (by omega) p
      have h' := apMass91 k p
      rw [sum_range_succ'] at h'
      simp only [q91_zero,zero_mul,add_zero] at h'
      have he : (∑ j ∈ range k,q91 (j+1)*Law91 (fun _=>1) (l++[j]) (k-1-j) (!p)) =
          ∑ j ∈ range k,q91 (j+1)*ap91 (k-(j+1)) (!p) := by
        apply sum_congr rfl
        intro j hj
        rw [ih _ (by omega),show k-1-j=k-(j+1) by omega]
      rw [he,← h'] at h
      exact mul_left_cancel₀ (by exact_mod_cast hk) h

#print axioms Law_const91
end EHReflect.Moments.Coupled
