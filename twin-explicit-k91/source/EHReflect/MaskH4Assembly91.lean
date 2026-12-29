import EHReflect.HybridFourierCaps91
import Mathlib.Data.Complex.ExponentialBounds
noncomputable section
namespace EHReflect.MaskFourier91
open EHReflect.Arithmetic.Hybrid91

theorem exp80_cap91 : Real.exp (-80:ℝ)≤2/10^35 := by
  have hl : (2718/1000:ℝ)≤Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hp:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2718/1000) hl 80
  have he : Real.exp 80=Real.exp 1^80 := by
    rw [show (80:ℝ)=((80:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  have hb : (5*10^34:ℝ)≤Real.exp 80 := (by norm_num : (5*10^34:ℝ)≤(2718/1000:ℝ)^80).trans (he.symm ▸ hp)
  rw [Real.exp_neg,←one_div]
  exact (one_div_le_one_div_of_le (by positivity : 0<(5*10^34:ℝ)) hb).trans_eq (by norm_num)

theorem H4_cap_assembly {b total small expo : ℝ} (hb : 0<b)
    (hsplit : total≤8*small+648*expo)
    (hsmall : small≤((12/5)/b+5664/5)*CH+16*CH1)
    (hexpo : expo≤2412*20*Real.exp (-80)/b) :
    total≤(5/10^13)/b+32/10^11 := by
  have he : Real.exp (-80:ℝ)≤2/10^35 := exp80_cap91
  have hx : expo≤2412*20*(2/10^35)/b := hexpo.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hb.le)
  have h1 : total≤c0Bound/b+c1Bound := by
    refine hsplit.trans ((add_le_add (mul_le_mul_of_nonneg_left hsmall (by norm_num))
      (mul_le_mul_of_nonneg_left hx (by norm_num))).trans_eq ?_)
    unfold c0Bound c1Bound
    ring
  exact h1.trans (add_le_add (div_le_div_of_nonneg_right c0_le hb.le) c1_le)
#print axioms H4_cap_assembly
end EHReflect.MaskFourier91
