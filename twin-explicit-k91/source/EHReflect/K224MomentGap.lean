import EHReflect.K224MomentPerm
import EHReflect.MomentSource
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section

theorem gap_bound_marked {f : Parts→ℝ} (hf : AllTests f) {δ : ℝ} (hδ : 0≤δ)
    (l r : Word) (n : ℕ)
    (h : ∀ᵐ t ∂simplex (l.length+r.length) 1, |defect l.length f t|≤δ) :
    |splitGap (integralMom f) l r n|≤coeff l r n*δ := by
  have h₁ := defect_int hf l r n
  have h₂ := (reduced_test l r n).integrable (s:=1) le_rfl
  have h₃ : |∫ t, mon (reduced l r n) t * defect l.length f t ∂simplex (l.length+r.length) 1| ≤
      raw unitDensity (reduced l r n) * δ := by
    simp only [raw,unitDensity,mul_one,red_len,Nat.add_sub_cancel,← integral_mul_const]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono_ae h₁.abs (h₂.mul_const _)
    filter_upwards [simplex_box (l.length+r.length) (s:=1) le_rfl,h] with t ht hd
    have hm := (mon_bounds (reduced l r n) ht.2).1
    rw [abs_mul,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left hd hm
  have hc := (coeff_bounds l r n (grade (parent l r n)) le_rfl).1
  rw [split_gap_integral hf,weight_step,abs_mul,abs_of_nonneg (mul_nonneg hc (weight_pos _).le)]
  refine (mul_le_mul_of_nonneg_left h₃ (mul_nonneg hc (weight_pos _).le)).trans_eq ?_
  rw [mul_assoc,←mul_assoc (weight _),←integralMom,unit_moment (by rw [red_len]; omega),one_mul]

def centerF (f : Parts→ℝ) (w : Word) : ℝ :=
  integralMom f w - integralMom f [0] - integralMom (error f) [0] * face w
def centerE (f : Parts→ℝ) (w : Word) : ℝ :=
  integralMom (error f) w - integralMom (error f) [0]

theorem centerF_source {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) (l r : Word) (n : ℕ) :
    splitGap (centerF f) l r n=coeff l r n * centerE f (n::(l++r)) := by
  have h := integral_source hf hs (grade (parent l r n)) l r n le_rfl
  have he := corrected_split (integralMom f) (integralMom (error f) [0]) l r n
  have shift : centerF f=(fun w=>corrected (integralMom f) (integralMom (error f) [0]) w - integralMom f [0]) := by
    funext w
    unfold centerF corrected
    ring
  rw [shift]
  unfold splitGap
  rw [av_sub,av_const]
  change (av n (fun i=>corrected (integralMom f) (integralMom (error f) [0]) (child l r n i))-
    integralMom f [0])-(corrected (integralMom f) (integralMom (error f) [0]) (parent l r n)-integralMom f [0])=_
  have h' : av n (fun i=>corrected (integralMom f) (integralMom (error f) [0]) (child l r n i))-
      corrected (integralMom f) (integralMom (error f) [0]) (parent l r n)=
      coeff l r n * integralMom (error f) (n::(l++r)) - integralMom (error f) [0]*coeff l r n := by
    change splitGap (corrected (integralMom f) (integralMom (error f) [0])) l r n=_
    rw [he,h]
  unfold centerE
  linarith only [h',show coeff l r n*(integralMom (error f) (n::(l++r))-integralMom (error f) [0])=
    coeff l r n*integralMom (error f) (n::(l++r))-integralMom (error f) [0]*coeff l r n by ring]

theorem centerE_split {f : Parts→ℝ} (l r : Word) (n : ℕ) :
    splitGap (centerE f) l r n=splitGap (integralMom (error f)) l r n := by
  unfold splitGap centerE
  rw [av_sub,av_const]
  ring

#print axioms gap_bound_marked
#print axioms centerF_source
#print axioms centerE_split
end
end EHReflect.Moments
