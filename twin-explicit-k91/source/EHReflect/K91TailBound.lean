import EHReflect.K91AffineDP
import EHReflect.CoupleInterior
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid

theorem wordBoundTail91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (hd : Pointwise (error f) δ)
    {w : Word} (hw : 0<w.length) (hp : 0∉w) {k : ℕ} (hg : grade w=k) :
    |integralMom f w-f [1]| ≤ 54*(k:ℝ)^4*δ := by
  have hK (j : ℕ) : j≤2^j := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hp : 0<2^k := by positivity
      omega
  have hu : (grade w:ℝ)≤2^k := by rw [hg]; exact_mod_cast hK k
  have H := interior hf hs hδ hd hw hp hu
  have hr : w.length≤k := by simp only [grade] at hg;omega
  rw [hg] at H
  have hr' : (w.length:ℝ)≤k := by exact_mod_cast hr
  have hk : (1:ℝ)≤k := by exact_mod_cast (by omega : 1≤k)
  have hh : (w.length:ℝ)+1+4*k ≤ 6*k := by linarith
  refine H.trans ?_
  have hmul := mul_le_mul hr' hh (by positivity) (by positivity)
  calc
    _ ≤ 9*(k:ℝ)^2*(k*(6*k))*δ := by
      exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hmul (show 0≤9*(k:ℝ)^2 by positivity)]) hδ
    _ = _ := by ring

theorem rankLaw_tail91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (hd : Pointwise (error f) δ)
    (r k : ℕ) (hk : 0<k) :
    |rankLaw91 (integralMom f) [] r k - f [1]*rankLaw91 (fun _=>1) [] r k| ≤
      (54*(k:ℝ)^4*δ)*rankLaw91 (fun _=>1) [] r k := by
  by_cases hr : r=0
  · subst r
    simp [rankLaw_zero91 _ _ hk.ne']
  unfold rankLaw91
  simp only [List.nil_append,← mul_div_assoc,← sub_div,abs_div,abs_of_nonneg (show 0≤(r.factorial:ℝ) by positivity)]
  rw [mul_sum,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro w hw
  by_cases hz : partitionWeight91 w=0
  · simp [hz]
  · have hpos : 0 ∉ w.map (fun i=>i-1) := by
      intro h
      obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact hz (weight_lowzero91 w i (by omega) hi)
    have hsize : 0∉w := fun h=>hz (weight_lowzero91 w 0 (Or.inl rfl) h)
    have hg : grade (w.map (fun i=>i-1))=k := (gradeSize91 w hsize).trans (Grid.mem.mp hw).2
    have hlen : 0<(w.map (fun i=>i-1)).length := by rw [List.length_map,(Grid.mem.mp hw).1]; omega
    have H := wordBoundTail91 hf hs hδ hd hlen hpos hg
    rw [mul_one,show partitionWeight91 w*integralMom f (w.map (fun i=>i-1))-f [1]*partitionWeight91 w =
      partitionWeight91 w*(integralMom f (w.map (fun i=>i-1))-f [1]) by ring,abs_mul,abs_of_nonneg (partitionWeight_nn91 _)]
    exact (mul_le_mul_of_nonneg_left H (partitionWeight_nn91 _)).trans_eq (by ring)

theorem Law_tail91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (hd : Pointwise (error f) δ)
    (k : ℕ) (hk : 0<k) (p : Bool) :
    |Law91 (integralMom f) [] k p-ap91 k p*f [1]| ≤ ap91 k p*(54*(k:ℝ)^4*δ) := by
  rw [← Law_const91 [] k p]
  unfold Law91 parityLaw91
  rw [mul_comm _ (f [1]),mul_sum,← sum_sub_distrib,mul_comm,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro r hr
  by_cases h : decide (r%2=1)=p
  · simp only [h,if_true]
    exact rankLaw_tail91 hf hs hδ hd r k hk
  · simp [h]

theorem signedLawTail91 {c : Parts → ℝ} (hc : AllTests c) (hs : SymmetricTest c)
    {M δ : ℝ} (hδ : 0≤δ) (hd : Pointwise (error (signed M c)) δ)
    (k : ℕ) (hk : 0<k) (p : Bool) :
    Law91 (integralMom c) [] k p ≤
      ap91 k p*((if p then c [1] else 2*M-c [1])+54*(k:ℝ)^4*δ) := by
  have hh := Law_tail91 (signed_all hc M) (signed_sym hs M) hδ hd k hk p
  rw [Law_signed91 hc M k hk p,signed_single] at hh
  have h1 := (abs_le.mp hh).1
  have h2 := (abs_le.mp hh).2
  cases p <;> simp at h1 h2 ⊢ <;> linarith only [h1,h2]

#print axioms signedLawTail91
end EHReflect.Moments.Coupled
