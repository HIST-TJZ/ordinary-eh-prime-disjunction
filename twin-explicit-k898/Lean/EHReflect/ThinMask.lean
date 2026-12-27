import EHReflect.ThinKernel
import EHReflect.LaneControl
import EHReflect.SieveSquare

/-! Profiles at the sampled logarithms. Their support and size are uniform over all deleted sets. -/
noncomputable section
namespace EHReflect.Resolution.Thin
open Short Finset Limit Arithmetic

variable {P D S : Finset ℕ} {v b : ℝ} {Y : ℕ}

open scoped Classical in
def mask (v b : ℝ) (P D : Finset ℕ) (x : ℝ) :=
  if ∃ S ∈ (P \ D).powerset, part v (Short.val S) = x then sieveProfile b x else 0

theorem mask_control (v : ℝ) (hb : 0 < b) (P D : Finset ℕ) :
    (Lane.squared (mask v b P D)).Controls 1 (2*b) := by
  rw [← one_pow 2]
  apply Lane.square_ctrl
  · intro x _
    rw [mask]
    split
    · rw [abs_of_nonneg (profile_bounded b x).1]
      exact (profile_bounded b x).2
    · norm_num
  · intro x hx
    simp [mask,profile_vanish hb hx.le]

theorem mask_in (h : S ∈ (P \ D).powerset) (v b : ℝ) :
    mask v b P D (part v (Short.val S)) = sieveProfile b (part v (Short.val S)) := by
  rw [mask,if_pos ⟨S,h,rfl⟩]

theorem mask_out (hP : Primes P) (hv : 0 < v) (b : ℝ)
    (hS : S ∈ P.powerset) (hn : S ∉ (P \ D).powerset) :
    mask v b P D (part v (Short.val S)) = 0 := by
  rw [mask,if_neg]
  rintro ⟨T,hT,he⟩
  have ht : T ∈ P.powerset := mem_powerset.mpr (Subset.trans (mem_powerset.mp hT) sdiff_subset)
  have ha := val_pos (primes_mono hP (mem_powerset.mp ht))
  have hb := val_pos (primes_mono hP (mem_powerset.mp hS))
  have hi : Short.val T = Short.val S := by
    have h := Real.strictMonoOn_log.injOn
      (show (Short.val T:ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; exact_mod_cast ha)
      (show (Short.val S:ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; exact_mod_cast hb)
      ((div_left_inj' hv.ne').mp he)
    exact_mod_cast h
  exact hn ((val_inj hP ht hS hi) ▸ hT)

theorem mask_unit (hP : Primes P) (hv : 0 < v) (b : ℝ)
    (hD : D ⊆ P) (hy : Y.primeFactors ⊆ D) :
    sieve v (mask v b P D) Y = 1 := by
  rw [sieve_expansion,sum_eq_single ∅]
  · have h := mask_in (P:=P) (D:=D) (S:=∅) (by simp) v b
    simpa [Short.val,profile_unit] using h
  · intro S hS hn
    have hs := Subset.trans (mem_powerset.mp hS) hy
    have ht : S ∉ (P \ D).powerset := by
      intro h
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hn
      exact (mem_sdiff.mp (mem_powerset.mp h hp)).2 (hs hp)
    exact mul_eq_zero_of_right _ (mask_out hP hv b (mem_powerset.mpr (Subset.trans hs hD)) ht)
  · simp

theorem mask_kernel (hP : Primes P) (hv : 0 < v) (b : ℝ) (D : Finset ℕ) :
    squareKernel v P (mask v b P D) = squareKernel v (P \ D) (sieveProfile b) := by
  have hd : (P \ D).powerset ⊆ P.powerset := fun _ h =>
    mem_powerset.mpr (Subset.trans (mem_powerset.mp h) sdiff_subset)
  rw [squareKernel,squareKernel,← sum_subset hd]
  · apply sum_congr rfl
    intro S hS
    rw [← sum_subset hd]
    · apply sum_congr rfl
      intro T hT
      rw [mask_in hS,mask_in hT]
    · intro T hT hn
      rw [mask_out hP hv b hT hn,mul_zero]
  · intro S hS hn
    apply sum_eq_zero
    intro T _
    rw [mask_out hP hv b hS hn,mul_zero,zero_mul]

#print axioms mask_control
#print axioms mask_in
#print axioms mask_out
#print axioms mask_unit
#print axioms mask_kernel

end EHReflect.Resolution.Thin
