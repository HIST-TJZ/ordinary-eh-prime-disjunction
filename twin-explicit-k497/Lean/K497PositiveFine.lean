import K497LocalActual
import EHReflect.ABudgetPositiveRank
import EHReflect.ABudgetFinePhysical
noncomputable section
open EHReflect.Moments.K497
namespace EHReflect.Moments.K497
open MeasureTheory Set Filter Coupled

theorem weighted_control {f : Parts → ℝ} {h C B : ℝ} (hf : AllTests f)
    (hh : 0≤h) (hh' : h<1) (hC : 0≤C) (hB : 0≤B)
    (hd : HeadPointwise f h C B) (N : ℕ) :
    Controlled (integralMom f) N ((N:ℝ)*(C+B*(N:ℝ)*h)) := by
  apply controlled_of_splits (hf.mass N)
  intro l r n hn
  have hpay := weighted_gap hf hh hh' hB hd l r n N hn
  obtain ⟨_,hc⟩ := coeff_bounds l r n N hn
  exact hpay.trans (mul_le_mul_of_nonneg_right hc (by positivity))

theorem weighted_integral_interior {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {h C B : ℝ} (hh : 0≤h) (hh' : h<1) (hC : 0≤C) (hB : 0≤B)
    (hd : HeadPointwise (error f) h C B) {w : Word} (hw : 0<w.length) (hp : 0∉w) :
    |integralMom f w-f [1]| ≤ 4*(grade w:ℝ)^4*(C+B*(grade w:ℝ)*h) := by
  have h := interior_stability (show 0≤(grade w:ℝ)*(C+B*(grade w:ℝ)*h) by positivity)
    (hf.mass _) (integral_source hf hs _) (weighted_control hf.error_all hh hh' hC hB hd _) w hw le_rfl hp
  rw [value_single] at h
  exact h.trans_eq (by ring)

theorem cap200_nn {A b s : ℝ} (hA : 0≤A) (hb : 0<b) (m : ℕ) : 0≤cap200 A b s m := by
  unfold cap200
  exact mul_nonneg ((show (0:ℝ)≤1600 by norm_num).trans (le_max_left _ _)) (by positivity)

theorem bad200_nn {A b s : ℝ} (hA : 0≤A) (hb : 0<b) : 0≤bad200 A b s := by unfold bad200;positivity

def total200 (A b s : ℝ) (m N : ℕ) : ℝ :=
    cap200 A b s m + bad200 A b s*(N:ℝ)*(200*s)

theorem total200_nn {A b s : ℝ} (hA : 0≤A) (hb : 0<b) (hs : 0≤s) (m N : ℕ) :
    0≤total200 A b s m N := by
  unfold total200
  exact add_nonneg (cap200_nn hA hb _) (mul_nonneg (mul_nonneg (bad200_nn hA hb) (Nat.cast_nonneg _)) (by positivity))

theorem total200_mono {A b s : ℝ} (hA : 0≤A) (hb : 0<b) (hs : 0≤s) (m : ℕ) {N P : ℕ}
    (hNP : N≤P) : total200 A b s m N≤total200 A b s m P := by
  unfold total200
  gcongr
  · exact bad200_nn hA hb

#print axioms weighted_integral_interior
end EHReflect.Moments.K497

namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments Moments.Completion
open ABudget (bridgePositive forwardBudget productMass_exact)

theorem joinedPositive497 {a c : Parts → ℝ} {M A b d : ℝ} {D G r : ℕ}
    (hb : 0<b) (hb1 : b≤1/2) (hd : 0<d) (hd1 : d≤1/256)
    (hD : 1≤(2:ℝ)^D*(b+2*d)) (hsmall : 200*(b+2*d)<1) (hA : 0≤A)
    (ha : Completion a M b 0 A) (hs : c [1]*switchWindow d=switchMoment a d)
    (hc : Completion c M b (2*d) A) (hm : Moments200 c M b (2*d) A)
    {w : Word} (hlen : 0<w.length) (hpos : 0∉w) (ho : Even w.length)
    (hu : Up 2 (grade w:ℝ) G) (hr : w.length≤r) :
    integralMom c w≤9*(2:ℝ)^(2*G)*(r:ℝ)*(r+1+4*(G:ℝ))*total200 A b (b+2*d) D (2^G) +
      (256/253)*forwardBudget A*b*(2+Real.log (1/b)) +
      2*(∫ t,a t ∂simplex 2 1)/switchWindow d := by
  have hhead := head200 hc hm hA hb (by positivity : 0≤2*d) hsmall hD
  have hx : (grade w:ℝ)≤2^G := by simpa only [zpow_natCast] using hu.hi
  have hx' : grade w≤2^G := by exact_mod_cast hx
  have hh := weighted_interior (signed_all hc.basic M) (signed_sym hc.symm M)
    (by positivity : 0≤200*(b+2*d)) hsmall (bad200_nn hA hb) (cap200_nn hA hb D) hhead hlen hpos hx
  rw [← even_moment hc.basic M hlen ho] at hh
  have hh' : integralMom c w-(2*M-c [1]) ≤
      9*(2:ℝ)^(2*G)*(r:ℝ)*(r+1+4*(G:ℝ))*total200 A b (b+2*d) D (2^G) := by
    refine (abs_le.mp hh).2.trans ?_
    change 9*(grade w:ℝ)^2*w.length*(w.length+1+4*(G:ℝ))*total200 A b (b+2*d) D (grade w)≤_
    rw [Nat.mul_comm 2 G,pow_mul]
    have hr' : (w.length:ℝ)≤r := by exact_mod_cast hr
    have hpay := total200_mono hA hb (by positivity : 0≤b+2*d) D hx'
    have hnn := total200_nn hA hb (by positivity : 0≤b+2*d) D (grade w)
    gcongr
  have he := bridgePositive hb hb1 hd hd1 hA ha hs
  refine (show integralMom c w≤_ from le_trans (le_of_eq (by ring : integralMom c w=
    (integralMom c w-(2*M-c [1]))+(2*M-c [1]))) (add_le_add hh' he)).trans_eq ?_
  ring

theorem fineThird497 {c : Parts → ℝ} {M A b : ℝ} {D : ℕ}
    (hb : 0<b) (hh : 200*b<1) (hA : 0≤A) (hD : 1≤(2:ℝ)^D*b)
    (hc : Completion c M b 0 A) (hm : Moments200 c M b 0 A) (hmiss : c [1]=0) :
    productMass c 2 ≤ (4*6^4/120:ℝ)*total200 A b b D 6 := by
  have hhead := head200 hc hm hA hb le_rfl (by simpa using hh) (by simpa using hD)
  simp only [add_zero] at hhead
  have hl : 0<(ones 3).length := by simp
  have ho : Odd (ones 3).length := by simp [show Odd 3 from ⟨1,rfl⟩]
  have he := weighted_integral_interior (signed_all hc.basic M) (signed_sym hc.symm M)
    (by positivity : 0≤200*b) hh (cap200_nn hA hb D) (bad200_nn hA hb)
    hhead hl (ones_pos 3)
  rw [← odd_moment hc.basic M hl ho,hmiss,sub_zero,ones_grade,productMass_exact,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<120)] at he
  apply (le_abs_self _).trans
  unfold total200
  push_cast at he ⊢
  norm_num at he ⊢
  linarith only [he]

#print axioms joinedPositive497
#print axioms fineThird497
end EHReflect.Resolution.K497
