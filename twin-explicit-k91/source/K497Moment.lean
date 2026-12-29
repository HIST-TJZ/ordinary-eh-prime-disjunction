import K497Weighted
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Set Filter Finset
open Coupled

theorem weighted_integral {f : Parts → ℝ} (hf : AllTests f) {h C B : ℝ}
    (hh : 0≤h) (hh' : h<1) (hB : 0≤B) (hd : HeadPointwise f h C B)
    (l r : Word) (n N : ℕ) (hn : grade (parent l r n)≤N) :
    weight (reduced l r n) * |∫ t,mon (reduced l r n) t*defect l.length f t
      ∂simplex (l.length+r.length) 1| ≤ C+B*(N:ℝ)*h := by
  let w := reduced l r n
  have hw : w.length=l.length+r.length+1 := red_len _ _ _
  have hpos : 0<w.length := by omega
  have hgrad : grade w≤N := by
    have he : grade (parent l r n) = grade w+1 := by
      simp only [w,grade,parent,reduced,List.sum_append,List.sum_cons,List.length_append,List.length_cons]
      omega
    omega
  have h₁ := defect_int hf l r n
  have h₂ := (reduced_test l r n).integrable (s:=1) le_rfl
  change Integrable (mon w) (simplex (l.length+r.length) 1) at h₂
  have h₃ : Integrable (fun t => mon w t*smallHead h t) (simplex (l.length+r.length) 1) := by
    have ht := (mon_test w).mul (smallHead_tests h w.length)
    rw [hw] at ht
    exact ht.integrable le_rfl
  have hI : |∫ t, mon w t*defect l.length f t ∂simplex (l.length+r.length) 1| ≤
      ∫ t, (mon w t)*C + B*(mon w t*smallHead h t) ∂simplex (l.length+r.length) 1 := by
    apply abs_integral_le_integral_abs.trans
    apply integral_mono_ae h₁.abs ((h₂.mul_const C).add (h₃.const_mul B))
    filter_upwards [simplex_box (l.length+r.length) (s:=1) le_rfl,
      hd _ _ (Nat.le_add_right l.length r.length)] with t ht he
    have hm := (mon_bounds w ht.2).1
    rw [abs_mul,abs_of_nonneg hm]
    exact (mul_le_mul_of_nonneg_left he hm).trans_eq (by simp only [Pi.add_apply]; ring)
  rw [integral_add (h₂.mul_const C) (h₃.const_mul B),integral_mul_const,integral_const_mul] at hI
  have ht := mul_le_mul_of_nonneg_left hI (weight_pos w).le
  have hU : weight w*(∫ t,mon w t ∂simplex (l.length+r.length) 1)=1 := by
    have he := unit_moment hpos
    unfold integralMom raw at he
    simpa [hw,unitDensity] using he
  have hM : weight w*(∫ t,mon w t*smallHead h t ∂simplex (l.length+r.length) 1)≤(grade w:ℝ)*h := by
    have he := normalized_smallHead w hpos hh hh'
    unfold integralMom raw at he
    rwa [hw,Nat.add_sub_cancel] at he
  have hM' := mul_le_mul_of_nonneg_left (hM.trans (mul_le_mul_of_nonneg_right (show (grade w:ℝ)≤(N:ℝ) by exact_mod_cast hgrad) hh)) hB
  change weight w*|∫ t,mon w t*defect l.length f t ∂simplex (l.length+r.length) 1|≤_
  refine ht.trans ?_
  calc
    _ = C*(weight w*∫ t,mon w t ∂simplex (l.length+r.length) 1)+B*(weight w*∫ t,mon w t*smallHead h t ∂simplex (l.length+r.length) 1) := by ring
    _ ≤ _ := by rw [hU,mul_one]; linarith

theorem weighted_gap {f : Parts → ℝ} (hf : AllTests f) {h C B : ℝ}
    (hh : 0≤h) (hh' : h<1) (hB : 0≤B) (hd : HeadPointwise f h C B)
    (l r : Word) (n N : ℕ) (hn : grade (parent l r n)≤N) :
    |splitGap (integralMom f) l r n|≤coeff l r n*(C+B*(N:ℝ)*h) := by
  have hI := weighted_integral hf hh hh' hB hd l r n N hn
  obtain ⟨hc,_⟩ := coeff_bounds _ _ _ _ hn
  have hw := (weight_pos (reduced l r n)).le
  rw [split_gap_integral hf,weight_step,abs_mul,abs_of_nonneg (mul_nonneg hc hw),mul_assoc]
  exact mul_le_mul_of_nonneg_left hI hc

theorem weighted_first {f : Parts → ℝ} (hf : AllTests f) {h C B : ℝ}
    (hh : 0≤h) (hh' : h<1) (hB : 0≤B) (hC : 0≤C) (hd : HeadPointwise f h C B)
    (N : ℕ) : Bounded (integralMom f) N ((N:ℝ)*(C+B*(N:ℝ)*h)) 0 := by
  intro l r p hg
  rw [zero_mul,add_zero]
  cases p with
  | zero => rw [jump_zero,abs_zero]; positivity
  | succ n =>
    rw [jump_succ]
    exact scale hg (weighted_gap hf hh hh' hB hd l r n N hg) (by positivity)

theorem weighted_interior {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {h C B : ℝ} (hh : 0≤h) (hh' : h<1) (hB : 0≤B) (hC : 0≤C)
    (hd : HeadPointwise (error f) h C B)
    {w : Word} (hw : 0<w.length) (hp : 0∉w)
    {G : ℕ} (hu : (grade w:ℝ)≤2^G) :
    |integralMom f w-f [1]|≤9*(grade w:ℝ)^2*w.length*(w.length+1+4*(G:ℝ))*(C+B*(grade w:ℝ)*h) := by
  have h₁ := weighted_first hf.error_all hh hh' hB hC hd (grade w)
  have h₂ := bound_second (anchor _) (by positivity : 0≤C+B*(grade w:ℝ)*h)
    (integral_source hf hs _) h₁
  have h := second (correct_anchor (anchor _) _) h₂ (by positivity) hu w hw le_rfl
  have h₀ : face [0] = 0 := by simp [face,grade]
  have h₃ : face w = 0 := by simp [face,List.count_eq_zero_of_not_mem hp]
  simp only [corrected,h₀,h₃,mul_zero,sub_zero,value_single] at h
  exact h.trans_eq (by ring)

#print axioms weighted_interior
end EHReflect.Moments.K497
