import EHReflect.DoubleConclusion

/-! Positive normalized monomial comparisons, with an explicit budget on total grade. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {n i N : ℕ} {f c : Parts → ℝ} {B : ℝ}

theorem raiseMon {w : Word} (hi : i < w.length) (hp : 0 ∉ w) :
    ∃ v : Word, v.length = w.length ∧ 0 ∉ v ∧ grade v = grade w+1 ∧
      ∃ k : ℝ, 0 ≤ k ∧ ∀ t : Parts, t.getD i 0 * mon w t = k * mon v t := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    simp only [List.mem_cons,not_or] at hp
    cases i with
    | zero =>
      refine ⟨(a+1)::w,rfl,by simp [hp.2],?_,(a:ℝ)+1,by positivity,?_⟩
      · simp only [grade,List.length_cons,List.sum_cons];omega
      · intro t
        rw [mon,mon,← mul_assoc,term_succ,mul_assoc]
    | succ i =>
      obtain ⟨v,hv,h₁,h₂,k,hk,h₃⟩ := ih (by simpa using hi) hp.2
      refine ⟨a::v,by simp [hv],by simp [hp.1,h₁],?_,k,hk,?_⟩
      · simp only [grade,List.length_cons,List.sum_cons] at h₂ ⊢
        omega
      · intro t
        have ht : t.getD (i+1) 0 = t.tail.getD i 0 := by cases t <;> simp
        rw [mon,mon,ht,mul_left_comm,h₃,mul_left_comm]

structure Dom (n : ℕ) (c : Parts → ℝ) (B : ℝ) (N : ℕ) (f : Parts → ℝ) : Prop where
  cont : Continuous f
  bound : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ N →
    (∫ t, mon w t*f t*c t ∂simplex n 1) ≤ B * (∫ t, mon w t*f t ∂simplex n 1)

theorem oneDom (h : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ N →
    integralMom c w ≤ B) : Dom n c B N (fun _ => 1) := by
  refine ⟨continuous_const,?_⟩
  intro w hl hp hd
  have hv := (h w hl hp hd).trans_eq (moment_const B (by omega : 0 < w.length)).symm
  unfold integralMom raw at hv
  have he := le_of_mul_le_mul_left hv (weight_pos w)
  simpa only [hl,Nat.add_sub_cancel,mul_one,integral_mul_const,mul_comm B] using he

theorem Dom.down (h : Dom n c B N f) {M : ℕ} (hm : M ≤ N) : Dom n c B M f :=
  ⟨h.cont,fun w hl hp hd => h.bound w hl hp (hd.trans hm)⟩

theorem Dom.byCoord (h : Dom n c B (N+1) f) (hi : i < n+1) :
    Dom n c B N (fun t => t.getD i 0*f t) := by
  refine ⟨(parts_coord i).mul h.cont,?_⟩
  intro w hl hp hd
  obtain ⟨v,hv,h₁,h₂,k,hk,h₃⟩ := raiseMon (by omega : i < w.length) hp
  have he : ∀ t : Parts, mon w t*(t.getD i 0*f t) = k*(mon v t*f t) := fun t => by
    rw [mul_left_comm,← mul_assoc,h₃,mul_assoc]
  simp_rw [he,mul_assoc k,integral_const_mul]
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (h.bound v (hv.trans hl) h₁ (by omega)) hk

#print axioms raiseMon
#print axioms oneDom
#print axioms Dom.byCoord

end EHReflect.Resolution.Geo
