import K497Moment
import EHReflect.K224OddSplitAbs
import EHReflect.ABudgetProductExact
import EHReflect.DensitySign
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Set Filter Finset Coupled
theorem weighted_integral_mark {f : Parts → ℝ} (hf : AllTests f) {h C B : ℝ}
    (hh : 0≤h) (hh' : h<1) (hB : 0≤B)
    (l r : Word) (n N : ℕ) (hn : grade (parent l r n)≤N)
    (hd : ∀ᵐ t ∂simplex (l.length+r.length) 1, |defect l.length f t|≤C+B*smallHead h t) :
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
      hd] with t ht he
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

theorem weighted_gap_mark {f : Parts → ℝ} (hf : AllTests f) {h C B : ℝ}
    (hh : 0≤h) (hh' : h<1) (hB : 0≤B)
    (l r : Word) (n N : ℕ) (hn : grade (parent l r n)≤N)
    (hd : ∀ᵐ t ∂simplex (l.length+r.length) 1, |defect l.length f t|≤C+B*smallHead h t) :
    |splitGap (integralMom f) l r n|≤coeff l r n*(C+B*(N:ℝ)*h) := by
  have hI := weighted_integral_mark hf hh hh' hB l r n N hn hd
  obtain ⟨hc,_⟩ := coeff_bounds _ _ _ _ hn
  have hw := (weight_pos (reduced l r n)).le
  rw [split_gap_integral hf,weight_step,abs_mul,abs_of_nonneg (mul_nonneg hc hw),mul_assoc]
  exact mul_le_mul_of_nonneg_left hI hc


theorem odd_224_weighted {a : Parts→ℝ} {M h Chead Cmix B : ℝ}
    (ha : AllTests a) (hs : SymmetricTest a) (hz : a [1]=0)
    (hh : 0≤h) (hh' : h<1) (hChead : 0≤Chead) (hCmix : 0≤Cmix) (hB : 0≤B)
    (hd : ∀ k i, i≤k → ∀ᵐ t ∂simplex k 1,
      |defect i (error (signed M a)) t| ≤ (if i=0 then Chead else Cmix)+B*smallHead h t) :
    productMass a 2 ≤ (20*(Chead+B*6*h)+15*(Cmix+B*6*h))/120 := by
  have h0 := odd_dual_split_abs (f:=signed M a) (signed_all ha M) (signed_sym hs M)
    (head:=Chead+B*6*h) (mixed:=Cmix+B*6*h) (by positivity) (by positivity) (by
      intro l r n hn
      have he := weighted_gap_mark (C:=if l.length=0 then Chead else Cmix) ((signed_all ha M).error_all) hh hh' hB l r n 6 (by omega) (hd _ _ (by omega))
      rw [centerE_split]
      by_cases hl : l.length=0 <;> simpa [hl] using he)
  unfold centerF at h0
  rw [value_single,show face [1,1,1]=0 by norm_num [face,grade],mul_zero,sub_zero] at h0
  have he := odd_moment ha M (w:=ones 3) (by simp) (by simp [show Odd 3 from ⟨1,rfl⟩])
  have he' : |integralMom a [1,1,1]-a [1]| =
      |integralMom (signed M a) [1,1,1]-signed M a [1]| := he
  rw [←he',hz,sub_zero] at h0
  have hp : integralMom a [1,1,1] = 120*productMass a 2 := EHReflect.Resolution.ABudget.productMass_exact a
  have hu := (le_abs_self (integralMom a [1,1,1])).trans h0
  rw [hp] at hu
  linarith only [hu]
#print axioms odd_224_weighted
end EHReflect.Moments.K497
