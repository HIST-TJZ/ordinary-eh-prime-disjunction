import EHReflect.K91SmoothedProfiles
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff

def broadG91 (t : ℝ) := Real.exp (-65*t)
def broadK91 (t : ℝ) := broadG91 t-broadMixed91 t
def broadTail91 (t : ℝ) := cumulative91 broadHi91 broadW91 t
def broadC691 (t : ℝ) := cumulative91 broadHi91 broadCoeff691 t
def broadPrime91 (t : ℝ) := -65*broadTail91 t*broadG91 t+6*broadC691 t*t^5
def broadDouble91 (t : ℝ) := 65^2*broadTail91 t*broadG91 t+30*broadC691 t*t^4

theorem broadG_deriv91 (t : ℝ) : HasDerivAt broadG91 (-65*broadG91 t) t := by
  convert ((hasDerivAt_id t).const_mul (-65)).exp using 1 <;> simp [broadG91] <;> ring

theorem broadCoeff_balance91 (t : ℝ) :
    -broadW91 t*broadG91 t+broadCoeff091 t-broadCoeff691 t*t^6=0 := by
  by_cases ht : t=0
  · subst t
    have h : broadW91 0=0 := mixWeight_zero_left91 broadRange91.1.le
    simp [broadCoeff091,broadCoeff691,h]
  · unfold broadCoeff091 broadCoeff691 broadG91
    field_simp [ht] <;> ring

theorem broadCoeff_balancePrime91 (t : ℝ) :
    65*broadW91 t*broadG91 t-6*broadCoeff691 t*t^5=0 := by
  by_cases ht : t=0
  · subst t
    have h : broadW91 0=0 := mixWeight_zero_left91 broadRange91.1.le
    simp [broadCoeff691,h]
  · unfold broadCoeff691 broadG91
    field_simp [ht] <;> ring

theorem broadMixed_hasDeriv91 (t : ℝ) : HasDerivAt broadMixed91 (broadPrime91 t) t := by
  have hW := cumulative_deriv91 (mixWeight_smooth91 broadLo91 broadHi91).continuous broadHi91 t
  have h0 := cumulative_deriv91 broadCoeff_smooth91.1.continuous broadHi91 t
  have h6 := cumulative_deriv91 broadCoeff_smooth91.2.continuous broadHi91 t
  have hg := broadG_deriv91 t
  have H := ((hW.mul hg).sub h0).add (h6.mul ((hasDerivAt_id t).pow 6))
  convert H using 1
  unfold broadPrime91 broadTail91 broadC691
  have hb := broadCoeff_balance91 t
  simp only [broadW91,id_eq,Nat.reduceSub,Nat.cast_ofNat,mul_one] at hb ⊢
  linear_combination -hb

theorem broadPrime_hasDeriv91 (t : ℝ) : HasDerivAt broadPrime91 (broadDouble91 t) t := by
  have hW := cumulative_deriv91 (mixWeight_smooth91 broadLo91 broadHi91).continuous broadHi91 t
  have h6 := cumulative_deriv91 broadCoeff_smooth91.2.continuous broadHi91 t
  have hg := broadG_deriv91 t
  have H := (((hW.const_mul (-65)).mul hg).add ((h6.const_mul 6).mul ((hasDerivAt_id t).pow 5)))
  convert H using 1
  unfold broadDouble91 broadTail91 broadC691
  have hb := broadCoeff_balancePrime91 t
  simp only [broadW91,id_eq,Nat.reduceSub,Nat.cast_ofNat,mul_one] at hb ⊢
  linear_combination -hb

theorem broad_deriv91 : deriv broadMixed91=broadPrime91 :=
  funext (fun t=>(broadMixed_hasDeriv91 t).deriv)

theorem broad_deriv291 : deriv (deriv broadMixed91)=broadDouble91 := by
  rw [broad_deriv91]
  exact funext (fun t=>(broadPrime_hasDeriv91 t).deriv)

theorem broadK_deriv91 (t : ℝ) :
    deriv broadK91 t= -65*(1-broadTail91 t)*broadG91 t-6*broadC691 t*t^5 := by
  have H := (broadG_deriv91 t).sub (broadMixed_hasDeriv91 t)
  change deriv broadK91 t=_ 
  rw [show deriv broadK91 t= -65*broadG91 t-broadPrime91 t from H.deriv]
  unfold broadPrime91
  ring

theorem broadG_hasDeriv291 (t : ℝ) : HasDerivAt (deriv broadG91) (65^2*broadG91 t) t := by
  rw [show deriv broadG91=(fun t=>-65*broadG91 t) from funext (fun x=>(broadG_deriv91 x).deriv)]
  convert (broadG_deriv91 t).const_mul (-65) using 1 <;> ring

theorem broadK_deriv291 (t : ℝ) :
    deriv (deriv broadK91) t=65^2*(1-broadTail91 t)*broadG91 t-30*broadC691 t*t^4 := by
  rw [show deriv broadK91=(fun t=>deriv broadG91 t-broadPrime91 t) from funext (fun t=>
    ((broadG_deriv91 t).sub (broadMixed_hasDeriv91 t)).deriv.trans (by rw [(broadG_deriv91 t).deriv]))]
  have H := (broadG_hasDeriv291 t).sub (broadPrime_hasDeriv91 t)
  rw [H.deriv]
  unfold broadDouble91
  ring

#print axioms broadMixed_hasDeriv91
#print axioms broadK_deriv291
end EHReflect
