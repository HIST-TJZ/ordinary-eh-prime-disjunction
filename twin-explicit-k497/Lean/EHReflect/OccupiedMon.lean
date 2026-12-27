import EHReflect.GridRank

/-! Multiply two simplex monomials without losing positivity or the total degree. -/
noncomputable section
namespace EHReflect.Resolution.Occupied
open Finset Moments Grid Geo Limit Filter Set MeasureTheory

variable {u w : Word} {D n : ℕ} {t : Parts}

theorem product (hl : u.length = w.length) (hp : 0 ∉ w) :
    ∃ z : Word, z.length = u.length ∧ 0 ∉ z ∧ z.sum = u.sum+w.sum ∧
      ∃ a : ℝ, 0 ≤ a ∧ ∀ t : Parts, mon u t*mon w t = a*mon z t := by
  induction u generalizing w with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp (show w.length=0 by simpa using hl.symm)
    exact ⟨[],rfl,by simp,rfl,1,one_pos.le,fun t => by simp [mon]⟩
  | cons x u ih =>
    cases w with
    | nil => simp at hl
    | cons y w =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [List.mem_cons,not_or] at hp
      obtain ⟨z,hz,hn,hs,a,ha,he⟩ := ih hl hp.2
      let b := ((x+y).factorial:ℝ)/((x.factorial:ℝ)*y.factorial)
      have hb : 0 ≤ b := by unfold b; positivity
      refine ⟨(x+y)::z,by simp only [List.length_cons,hz],?_,?_,b*a,mul_nonneg hb ha,?_⟩
      · rw [List.mem_cons,not_or]
        exact ⟨by omega,hn⟩
      · simp only [List.sum_cons,hs]
        omega
      · intro t
        have hh (p : ℝ) : term x p * term y p = b * term (x+y) p := by
          unfold term b
          rw [pow_add]
          field_simp
          ring
        simp only [mon]
        rw [mul_mul_mul_comm,hh,he]
        ring

theorem product_compare {c : Parts → ℝ} {B : ℝ}
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*D → integralMom c w ≤ B)
    (hu : u.length = n+1) (hg : grade u = D) (hw : w.length = n+1)
    (hs : w.sum = D) (hp : 0 ∉ w) :
    (∫ t, mon u t * mon w t * c t ∂simplex n 1) ≤
      B*(∫ t, mon u t * mon w t ∂simplex n 1) := by
  obtain ⟨z,hz,hn,hv,a,ha,he⟩ := product (hu.trans hw.symm) hp
  have hd : grade z ≤ 2*D := by unfold grade at hg ⊢; omega
  have ht := (oneDom hm).bound z (hz.trans hu) hn hd
  simp only [mul_one] at ht
  simp_rw [he,mul_assoc a,integral_const_mul]
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left ht ha

#print axioms product
#print axioms product_compare

end EHReflect.Resolution.Occupied
