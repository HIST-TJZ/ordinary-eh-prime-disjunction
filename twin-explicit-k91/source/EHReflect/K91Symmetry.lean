import EHReflect.K91Chain
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset

def rawS91 (f : Parts → ℝ) (w : Word) (s : ℝ) :=
  ∫ t, mon w t * f t ∂simplex (w.length-1) s

theorem rawS91_perm {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {w v : Word} (hp : w.Perm v) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    rawS91 f w s = rawS91 f v s := by
  induction hp generalizing f s with
  | nil => rfl
  | cons a hp ih =>
    rename_i w v
    cases w with
    | nil =>
      have hv := hp.length_eq
      simp at hv
      rw [List.eq_nil_of_length_eq_zero hv.symm]
    | cons j w =>
      have he := hp.length_eq
      let F : Parts → ℝ := fun t => mon (a::j::w) t * f t
      let G : Parts → ℝ := fun t => mon (a::v) t * f t
      have hF : STest (w.length+2) F := by exact (mon_test (a::j::w)).mul (hf _)
      have hG : STest (w.length+2) G := by
        have h := (mon_test (a::v)).mul (hf _)
        simpa only [List.length_cons,← he] using h
      unfold rawS91
      have he' : (a::v).length-1=w.length+1 := by simp only [List.length_cons] at he ⊢; omega
      rw [he']
      simp only [List.length_cons,Nat.add_sub_cancel]
      rw [show (∫ t, mon (a::j::w) t * f t ∂simplex (w.length+1) s) =
          ∫ t, F t ∂simplex (w.length+1) s by rfl,
          show (∫ t, mon (a::v) t * f t ∂simplex (w.length+1) s) =
          ∫ t, G t ∂simplex (w.length+1) s by rfl,
          hF.split h0 h1,hG.split h0 h1]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le h0] at hx
      let g : Parts → ℝ := fun t => f (x::t)
      have hg : AllTests g := fun n => (hf (n+1)).cons ⟨hx.1,hx.2.trans h1⟩
      have hgs : SymmetricTest g := fun u v hp => hs _ _ (hp.cons x)
      have hi := ih hg hgs (sub_nonneg.mpr hx.2) (by linarith [hx.1])
      simp only [rawS91] at hi
      simp only [F,G,residual,mon_cons]
      simp only [mul_assoc]
      rw [integral_const_mul,integral_const_mul]
      exact congrArg (fun y => term a x*y) (by
        simpa only [g,List.length_cons,Nat.add_sub_cancel,show v.length-1=w.length by simp only [List.length_cons] at he; omega] using hi)
  | swap a b w =>
    unfold rawS91
    simp only [List.length_cons,Nat.add_sub_cancel]
    apply ((mon_test (b::a::w)).mul (hf _)).exchange ((mon_test (a::b::w)).mul (hf _)) _ h0 h1
    intro x y t
    simp only [mon_cons]
    rw [hs _ _ (List.Perm.swap _ _ _)]
    ring
  | trans p q ihp ihq => exact (ihp hf hs h0 h1).trans (ihq hf hs h0 h1)

theorem integralMom_perm91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {w v : Word} (hp : w.Perm v) : integralMom f w=integralMom f v := by
  unfold integralMom weight
  have he : grade w=grade v := by simp only [grade,hp.sum_eq,hp.length_eq]
  rw [he]
  exact congrArg (fun x => ((grade v-1).factorial:ℝ)*x) (rawS91_perm hf hs hp zero_le_one le_rfl)

#print axioms integralMom_perm91
end EHReflect.Moments
