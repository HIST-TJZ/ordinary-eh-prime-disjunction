import EHReflect.CrossLane224

noncomputable section
namespace EHReflect.Arithmetic.MaskCross224
open Short Finset
open scoped Classical
open CrossLane224 (kernel)

def maskF (v : ℝ) (P D : Finset ℕ) (F : ℝ→ℝ) (x : ℝ) :=
  if ∃ S∈(P\D).powerset,part v (Short.val S)=x then F x else 0

theorem mask_in {P D S : Finset ℕ} (h : S∈(P\D).powerset) (v : ℝ) (F : ℝ→ℝ) :
    maskF v P D F (part v (Short.val S))=F (part v (Short.val S)) := by
  rw [maskF,if_pos ⟨S,h,rfl⟩]

theorem mask_out {P D S : Finset ℕ} (hP : Primes P) {v : ℝ} (hv : 0<v) (F : ℝ→ℝ)
    (hS : S∈P.powerset) (hn : S∉(P\D).powerset) :
    maskF v P D F (part v (Short.val S))=0 := by
  rw [maskF,if_neg]
  rintro ⟨T,hT,he⟩
  have ht : T∈P.powerset := mem_powerset.mpr (Subset.trans (mem_powerset.mp hT) sdiff_subset)
  have ha := val_pos (primes_mono hP (mem_powerset.mp ht))
  have hb := val_pos (primes_mono hP (mem_powerset.mp hS))
  have hi : Short.val T=Short.val S := by
    have h := Real.strictMonoOn_log.injOn
      (show (Short.val T:ℝ)∈Set.Ioi 0 by rw [Set.mem_Ioi];exact_mod_cast ha)
      (show (Short.val S:ℝ)∈Set.Ioi 0 by rw [Set.mem_Ioi];exact_mod_cast hb)
      ((div_left_inj' hv.ne').mp he)
    exact_mod_cast h
  exact hn ((val_inj hP ht hS hi) ▸ hT)

theorem mask_cross {P D : Finset ℕ} (hP : Primes P) {v : ℝ} (hv : 0<v) (F G : ℝ→ℝ) :
    kernel v P (maskF v P D F) (maskF v P D G)=kernel v (P\D) F G := by
  have hd : (P\D).powerset⊆P.powerset := fun _ h =>
    mem_powerset.mpr (Subset.trans (mem_powerset.mp h) sdiff_subset)
  rw [kernel,kernel,← sum_subset hd]
  · apply sum_congr rfl
    intro S hS
    rw [← sum_subset hd]
    · apply sum_congr rfl
      intro T hT
      rw [mask_in hS,mask_in hT]
    · intro T hT hn
      rw [mask_out hP hv G hT hn,mul_zero]
  · intro S hS hn
    apply sum_eq_zero
    intro T _
    rw [mask_out hP hv F hS hn,mul_zero,zero_mul]

theorem mask_ctrl {P D : Finset ℕ} {v : ℝ} {F G : ℝ→ℝ} {A B a b : ℝ}
    (hf : ∀ x,0≤x → |F x|≤A) (hg : ∀ x,0≤x → |G x|≤B)
    (hF : ∀ x,a<x → F x=0) (hG : ∀ x,b<x → G x=0) :
    CrossLane224.Controls (maskF v P D F) (maskF v P D G) (A*B) (a+b) := by
  apply CrossLane224.cross_ctrl
  · intro x hx; unfold maskF; split
    · exact hf x hx
    · rw [abs_zero]; exact (abs_nonneg _).trans (hf x hx)
  · intro x hx; unfold maskF; split
    · exact hg x hx
    · rw [abs_zero]; exact (abs_nonneg _).trans (hg x hx)
  · intro x hx; simp [maskF,hF x hx]
  · intro x hx; simp [maskF,hG x hx]

theorem mask_gram {ι : Type*} (J : Finset ι) {P D : Finset ℕ} (hP : Primes P) (hD : D⊆P)
    {v : ℝ} (hv : 0<v) (F : ι→ℝ→ℝ) (c : ι→ℝ) :
    EHReflect.Resolution.Thin.keep D *
        (∑ i∈J,∑ j∈J,c i*c j*kernel v P (maskF v P D (F i)) (maskF v P D (F j)))≤
      ∑ i∈J,∑ j∈J,c i*c j*kernel v P (F i) (F j) := by
  simp_rw [mask_cross hP hv]
  rw [CrossLane224.gram_form,CrossLane224.gram_form]
  exact EHReflect.Resolution.Thin.erase_square hP hD v _

#print axioms mask_cross
#print axioms mask_gram
end EHReflect.Arithmetic.MaskCross224
