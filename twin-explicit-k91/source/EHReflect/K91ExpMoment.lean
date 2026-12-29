import EHReflect.K91HybridEnergy2
noncomputable section
namespace EHReflect.Resolution.K91
open Finset MeasureTheory Set
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def momA (q : ℝ) (n : ℕ) := (n.factorial:ℝ)/q^(n+1)
def momB (q : ℝ) (n : ℕ) := momA q n*(∑ j∈range (n+1),q^j/(j.factorial:ℝ))

theorem momA_succ {q : ℝ} (hq : 0<q) (n : ℕ) :
    momA q (n+1)=((n:ℝ)+1)/q*momA q n := by
  unfold momA
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp [hq.ne']
  ring

theorem momB_succ {q : ℝ} (hq : 0<q) (n : ℕ) :
    momB q (n+1)=1/q+((n:ℝ)+1)/q*momB q n := by
  unfold momB
  rw [momA_succ hq,show n+1+1=(n+1).succ by rfl,sum_range_succ]
  have hf : (Nat.factorial n:ℝ)≠0 := by positivity
  have hn : (n:ℝ)+1≠0 := by positivity
  unfold momA
  rw [Nat.factorial_succ]
  push_cast
  field_simp [hq.ne',hf,hn]
  ring

theorem expAntiD {q : ℝ} (hq : 0<q) (x : ℝ) :
    HasDerivAt (fun x:ℝ=> -Real.exp (-q*x)/q) (Real.exp (-q*x)) x := by
  have h := ((((Real.hasDerivAt_exp (-q*x)).comp x ((hasDerivAt_id' x).const_mul (-q))).neg).div_const q)
  convert h using 1
  field_simp [hq.ne']

theorem exp_moment_rec {q : ℝ} (hq : 0<q) (n : ℕ) :
    (∫ x in (0:ℝ)..1,x^(n+1)*Real.exp (-q*x)) =
      -Real.exp (-q)/q+((n:ℝ)+1)/q*(∫ x in (0:ℝ)..1,x^n*Real.exp (-q*x)) := by
  let u := fun x:ℝ=>x^(n+1)
  let v := fun x:ℝ=> -Real.exp (-q*x)/q
  have hu : Continuous u := by unfold u;fun_prop
  have hv : Continuous v := by unfold v;fun_prop
  have hu' (x : ℝ) : HasDerivAt u (((n:ℝ)+1)*x^n) x := by
    unfold u
    simpa only [Nat.cast_succ,Nat.add_sub_cancel] using (hasDerivAt_pow (n:=n+1) x)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(0:ℝ)) (b:=1) hu.continuousOn hv.continuousOn
    (fun x _=>hu' x) (fun x _=>expAntiD hq x)
    ((show Continuous (fun x:ℝ=>((n:ℝ)+1)*x^n) from by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x:ℝ=>Real.exp (-q*x)) from by fun_prop).intervalIntegrable _ _)
  unfold u v at h
  simp only [one_pow,mul_neg,one_mul,mul_one,zero_pow (Nat.succ_ne_zero n),zero_mul,sub_zero] at h
  have he : (fun x:ℝ=>((n:ℝ)+1)*x^n*(-Real.exp (-q*x)/q)) =
      fun x=> -((n:ℝ)+1)/q*(x^n*Real.exp (-q*x)) := by funext x;ring
  rw [he,intervalIntegral.integral_const_mul] at h
  rw [h]
  ring

theorem exp_moment_formula {q : ℝ} (hq : 0<q) (n : ℕ) :
    (∫ x in (0:ℝ)..1,x^n*Real.exp (-q*x))=momA q n-Real.exp (-q)*momB q n := by
  induction n with
  | zero =>
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=(0:ℝ)) (b:=1) (fun x _=>expAntiD hq x)
      ((show Continuous (fun x:ℝ=>Real.exp (-q*x)) from by fun_prop).intervalIntegrable _ _)
    simp only [pow_zero,one_mul,mul_one,mul_zero,neg_zero,Real.exp_zero] at h ⊢
    simp [momA,momB,sum_range_succ]
    simp_rw [neg_mul] at h
    rw [h]
    ring
  | succ n ih =>
    rw [exp_moment_rec hq,ih,momA_succ hq,momB_succ hq]
    ring
#print axioms exp_moment_formula
end EHReflect.Resolution.K91
