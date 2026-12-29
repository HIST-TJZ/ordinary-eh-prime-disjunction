import EHReflect.K91LocalDefect
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid MeasureTheory
theorem aggregateMomentLocal91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (alpha : ℕ → Bool → ℕ → ℝ) (ha : ∀ k p r, 0≤alpha k p r)
    (k : ℕ) (hk : 0<k) (p : Bool) (hd : LocalPoint91 (error f) δ k) :
    |Law91 (integralMom f) [] k p-ap91 k p*f [1]| ≤
      ap91 k p * (2*(k:ℝ)^2*δ*chainFee91 alpha k k p 1) := by
  let E := integralMom (error f) [0]
  let F := corrected (integralMom f) E
  have H := Law_drift91 F (corrected_perm91 (fun w v hp => integralMom_perm91 hf hs hp) E)
    k [] k p hk le_rfl
  have hbound := bound_second91 (anchor (error f)) hδ (integral_source hf hs k)
      (bound_firstLocal91 hf.error_all hδ k hd)
  have hg : grade (node [] [] (k-1)) ≤ k := by rw [node_grade]; simp [grade]; omega
  have H' := chainFeeBound91 (show 0 ≤ 2*(k:ℝ)^2*δ by positivity)
    hbound alpha ha k [] k p hg
  have haF : F (node [] [] (k-1))=f [1] := by
    have he := correct_anchor (anchor f) E (k-1)
    change F [k-1]=f [1]
    rw [show F [k-1]=F [0] from he]
    simp [F,corrected,face,grade,value_single]
  rw [haF,show Law91 F [] k p=Law91 (integralMom f) [] k p from Law_correct91 _ _ _ _] at H
  rw [← H,abs_mul,abs_of_nonneg (ap91_nn _ _)]
  exact mul_le_mul_of_nonneg_left H' (ap91_nn _ _)

theorem signedLawBoundLocal91 {c : Parts → ℝ} (hc : AllTests c) (hs : SymmetricTest c)
    {M δ : ℝ} (hδ : 0≤δ)
    (alpha : ℕ → Bool → ℕ → ℝ) (ha : ∀ k p r,0≤alpha k p r)
    (k : ℕ) (hk : 0<k) (p : Bool) (hd : LocalPoint91 (error (signed M c)) δ k) :
    Law91 (integralMom c) [] k p ≤
      ap91 k p*((if p then c [1] else 2*M-c [1]) +
        2*(k:ℝ)^2*δ*chainFee91 alpha k k p 1) := by
  have hh := aggregateMomentLocal91 (signed_all hc M) (signed_sym hs M) hδ alpha ha k hk p hd
  rw [Law_signed91 hc M k hk p,signed_single] at hh
  have h1 := (abs_le.mp hh).1
  have h2 := (abs_le.mp hh).2
  cases p <;> simp at h1 h2 ⊢ <;> linarith only [h1,h2]


#print axioms signedLawBoundLocal91
end EHReflect.Moments.Coupled
