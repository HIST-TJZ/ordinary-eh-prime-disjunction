import EHReflect.K91LocalLaw
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid MeasureTheory
theorem largeGradePow91 (k : ℕ) (hk : 185≤k) : k≤2^(k/16) := by
  have hq : 8≤k/16 := by omega
  have aux (q : ℕ) (h : 8≤q) : 16*(q+1)≤2^q := by
    induction q,h using Nat.le_induction with
    | base => norm_num
    | succ q hq ih =>
      rw [pow_succ]
      omega
  have hh := aux (k/16) hq
  have hm := Nat.mod_lt k (by norm_num : 0<16)
  have hd := Nat.mod_add_div k 16
  omega

theorem wordBoundTailSharp91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ)
    {w : Word} (hw : 0<w.length) (hp : 0∉w) {k : ℕ} (hg : grade w=k)
    (hk : 185≤k) (hd : LocalPoint91 (error f) δ k) :
    |integralMom f w-f [1]| ≤ (17/5)*(k:ℝ)^4*δ := by
  have hfirst := bound_firstLocal91 hf.error_all hδ k hd
  have hsecond := bound_second (anchor _) hδ (integral_source hf hs k) hfirst
  have H0 := second (correct_anchor (anchor _) _) hsecond (by positivity)
    (show (k:ℝ)≤2^(k/16) by exact_mod_cast largeGradePow91 k hk) w hw hg.le
  have h₀ : face [0] = 0 := by simp [face,grade]
  have h₃ : face w = 0 := by simp [face,List.count_eq_zero_of_not_mem hp]
  simp only [corrected,h₀,h₃,mul_zero,sub_zero,value_single] at H0
  have H : |integralMom f w-f [1]| ≤ 9*(k:ℝ)^2*w.length*(w.length+1+4*((k/16:ℕ):ℝ))*δ := by
    exact H0.trans_eq (by ring)
  have aux (l : Word) (h : 0∉l) : l.length≤l.sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.mem_cons,not_or] at h
      simp only [List.length_cons,List.sum_cons]
      have hh := ih h.2
      omega
  have hlen := aux w hp
  have hr : 2*w.length≤k := by simp only [grade] at hg; omega
  have hr' : (w.length:ℝ)≤(k:ℝ)/2 := by
    have hh : (2:ℝ)*w.length≤k := by exact_mod_cast hr
    linarith
  have hG : ((k/16:ℕ):ℝ)≤(k:ℝ)/16 := by
    have hh : (16:ℝ)*(k/16:ℕ)≤k := by exact_mod_cast (show 16*(k/16)≤k by have hh := Nat.div_mul_le_self k 16; omega)
    linarith
  have hh : (w.length:ℝ)+1+4*((k/16:ℕ):ℝ) ≤ 3*(k:ℝ)/4+1 := by linarith
  have hmul := mul_le_mul hr' hh (by positivity) (by positivity)
  have hk' : (185:ℝ)≤k := by exact_mod_cast hk
  have hsmall : 9*((k:ℝ)/2*(3*(k:ℝ)/4+1)) ≤ (17/5)*(k:ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0≤(k:ℝ) by positivity) (sub_nonneg.mpr hk')]
  refine H.trans ?_
  apply mul_le_mul_of_nonneg_right _ hδ
  calc
    _ ≤ 9*(k:ℝ)^2*((k:ℝ)/2*(3*(k:ℝ)/4+1)) := by nlinarith only [mul_le_mul_of_nonneg_left hmul (show 0≤9*(k:ℝ)^2 by positivity)]
    _ = (k:ℝ)^2*(9*((k:ℝ)/2*(3*(k:ℝ)/4+1))) := by ring
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq (by ring)

theorem rankLaw_tailSharp91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ)
    (r k : ℕ) (hk : 185≤k) (hd : LocalPoint91 (error f) δ k) :
    |rankLaw91 (integralMom f) [] r k - f [1]*rankLaw91 (fun _=>1) [] r k| ≤
      ((17/5)*(k:ℝ)^4*δ)*rankLaw91 (fun _=>1) [] r k := by
  by_cases hr : r=0
  · subst r
    simp [rankLaw_zero91 _ _ (by omega : k≠0)]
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
    have H := wordBoundTailSharp91 hf hs hδ hlen hpos hg hk hd
    rw [mul_one,show partitionWeight91 w*integralMom f (w.map (fun i=>i-1))-f [1]*partitionWeight91 w =
      partitionWeight91 w*(integralMom f (w.map (fun i=>i-1))-f [1]) by ring,abs_mul,abs_of_nonneg (partitionWeight_nn91 _)]
    exact (mul_le_mul_of_nonneg_left H (partitionWeight_nn91 _)).trans_eq (by ring)

theorem Law_tailSharp91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ)
    (k : ℕ) (hk : 185≤k) (p : Bool) (hd : LocalPoint91 (error f) δ k) :
    |Law91 (integralMom f) [] k p-ap91 k p*f [1]| ≤ ap91 k p*((17/5)*(k:ℝ)^4*δ) := by
  rw [← Law_const91 [] k p]
  unfold Law91 parityLaw91
  rw [mul_comm _ (f [1]),mul_sum,← sum_sub_distrib,mul_comm,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro r hr
  by_cases h : decide (r%2=1)=p
  · simp only [h,if_true]
    exact rankLaw_tailSharp91 hf hs hδ r k hk hd
  · simp [h]

theorem signedLawTailSharp91 {c : Parts → ℝ} (hc : AllTests c) (hs : SymmetricTest c)
    {M δ : ℝ} (hδ : 0≤δ)
    (k : ℕ) (hk : 185≤k) (p : Bool) (hd : LocalPoint91 (error (signed M c)) δ k) :
    Law91 (integralMom c) [] k p ≤
      ap91 k p*((if p then c [1] else 2*M-c [1])+(17/5)*(k:ℝ)^4*δ) := by
  have hh := Law_tailSharp91 (signed_all hc M) (signed_sym hs M) hδ k hk p hd
  rw [Law_signed91 hc M k (by omega) p,signed_single] at hh
  have h1 := (abs_le.mp hh).1
  have h2 := (abs_le.mp hh).2
  cases p <;> simp at h1 h2 ⊢ <;> linarith only [h1,h2]



#print axioms signedLawTailSharp91
end EHReflect.Moments.Coupled
