import EHReflect.K224RearLocal
import Mathlib.Data.Complex.ExponentialBounds
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Set Filter Finset Coupled Limit Completion

theorem log_cap16 {s : ℝ} {m : ℕ} (hs : 0<s) (hm : 1≤(2:ℝ)^m*s) :
    Real.log (1/(16*s))≤(7/10:ℝ)*m-27/10 := by
  have hd : 1/s≤(2:ℝ)^m := (div_le_iff₀ hs).2 hm
  have he := Real.log_le_log (div_pos zero_lt_one hs) hd
  rw [Real.log_pow] at he
  have hlog : Real.log 2 ≤ 7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hlogl : (69/100:ℝ) ≤ Real.log 2 := (by norm_num : (69/100:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  have hl16 : (27/10:ℝ) ≤ Real.log 16 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num
    linarith only [hlogl]
  rw [Real.log_div one_ne_zero (mul_pos (by norm_num) hs).ne',Real.log_mul (by norm_num : (16:ℝ)≠0) hs.ne',Real.log_one]
  rw [Real.log_div one_ne_zero hs.ne',Real.log_one] at he
  linarith only [he,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m),hl16]

def rearCap16 (s c : ℝ) (m N : ℕ) : ℝ :=
  max (32*c) (16*c+2*c*c*(1+7/10*m-27/10))+4*16^3*N*s

theorem rear16 {a : Parts→ℝ} {M A b τ c : ℝ} {m : ℕ}
    (ha : Completion a M b τ A) (hA : 0≤A) (hb : 0<b) (hτ : 0≤τ)
    (hc : 0≤c) (hc' : c≤8) (hroom : 16*(b+τ)<1) (hm : 1≤(2:ℝ)^m*(b+τ))
    (hl : Almost (fun t => 16*(b+τ)<firstVal t →
      |quad M a t|≤A*c*(b+τ)/b ∧ |cubic M a t|≤A*c^2*(b+τ)^2/b))
    {w : Word} (hlen : 0<w.length) (hpos : 0∉w) (heven : Even w.length)
    {G : ℕ} (hgrade : (grade w:ℝ)≤2^G) :
    integralMom a w ≤ 2*M-a [1]+3*(grade w:ℝ)^2*((w.length:ℝ)-1)*
        (w.length/2+1+4*(7/10:ℝ)*G)*(A*(b+τ)^2/b)*rearCap16 (b+τ) c m (grade w) := by
  let s := b+τ
  let F := A*s^2/b
  have hs : 0<s := add_pos_of_pos_of_nonneg hb hτ
  have hF : 0≤F := by dsimp [F];positivity
  have hC : 0≤A*c*s/b := by positivity
  have hD : 0≤A*c^2*s^2/b := by positivity
  have hCD : 2*(A*c^2*s^2/b) ≤ (A*c*s/b)*(16*s) := by
    have hh : 0≤F*c*(8-c) := mul_nonneg (mul_nonneg hF hc) (sub_nonneg.mpr hc')
    calc
      _ = 2*F*c^2 := by dsimp [F];ring
      _ ≤ 16*F*c := by nlinarith only [hh]
      _ = _ := by dsimp [F];ring
  have hu := rear_local_harmonic ha hA hb (show 0<16*s by positivity) hroom hC hD hCD hl hlen hpos heven hgrade
  have hlog := log_cap16 hs hm
  have hlogmul := mul_le_mul_of_nonneg_left hlog (show 0≤2*F*c*c by positivity)
  have h1 : 2*(A*c*s/b)*(16*s)=F*(32*c) := by dsimp [F];ring
  have h2 : (A*c*s/b)*(16*s)+2*(A*c^2*s^2/b)+2*(A*c^2*s^2/b)*Real.log (1/(16*s)) ≤
      F*(16*c+2*c*c*(1+7/10*m-27/10)) := by
    have hh : (A*c*s/b)*(16*s)+2*(A*c^2*s^2/b)+2*(A*c^2*s^2/b)*Real.log (1/(16*s)) =
        16*F*c+2*F*c*c+2*F*c*c*Real.log (1/(16*s)) := by dsimp [F];ring
    rw [hh]
    linarith only [hlogmul]
  have hmax : max (2*(A*c*s/b)*(16*s)) ((A*c*s/b)*(16*s)+2*(A*c^2*s^2/b)+
       2*(A*c^2*s^2/b)*Real.log (1/(16*s))) ≤ F*max (32*c) (16*c+2*c*c*(1+7/10*m-27/10)) := by
    apply max_le
    · rw [h1]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hF
    · exact h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hF)
  have hbad : 4*(A/b)*(16*s)^2*(grade w:ℝ)*(16*s)=F*(4*16^3*(grade w:ℝ)*s) := by dsimp [F];ring
  have hcoef : 0≤3*(grade w:ℝ)^2*((w.length:ℝ)-1)*(w.length/2+1+4*(7/10:ℝ)*G) := by
    have hlenr : (1:ℝ)≤w.length := by exact_mod_cast hlen
    have hsub : 0≤(w.length:ℝ)-1 := sub_nonneg.mpr hlenr
    exact mul_nonneg (mul_nonneg (by positivity) hsub) (by positivity)
  have ht : max (2*(A*c*s/b)*(16*s)) ((A*c*s/b)*(16*s)+2*(A*c^2*s^2/b)+
       2*(A*c^2*s^2/b)*Real.log (1/(16*s)))+4*(A/b)*(16*s)^2*(grade w:ℝ)*(16*s)≤F*rearCap16 s c m (grade w) := by
    rw [hbad,rearCap16]
    calc
      _ ≤ F*max (32*c) (16*c+2*c*c*(1+7/10*m-27/10))+F*(4*16^3*(grade w:ℝ)*s) := add_le_add_right hmax _
      _ = _ := by ring
  refine hu.trans ?_
  change _≤2*M-a [1]+3*(grade w:ℝ)^2*((w.length:ℝ)-1)*(w.length/2+1+4*(7/10:ℝ)*G)*F*rearCap16 s c m (grade w)
  rw [mul_assoc (3*(grade w:ℝ)^2*((w.length:ℝ)-1)*(w.length/2+1+4*(7/10:ℝ)*G))]
  exact add_le_add_left (mul_le_mul_of_nonneg_left ht hcoef) _
#print axioms rear16
end EHReflect.Moments.K497
