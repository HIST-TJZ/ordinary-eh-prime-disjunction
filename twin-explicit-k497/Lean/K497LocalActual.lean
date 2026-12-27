import K497Moment
import K497DWeighted
import Calibrate51
import Mathlib.Data.Complex.ExponentialBounds
noncomputable section
namespace EHReflect.Limit
open MeasureTheory Filter Set Topology Moments
variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair}
    {a c : Pair → Parts} {d : Parts → ℝ} {b τ M A : ℝ}

def Moments200 (a : Parts → ℝ) (M b τ A : ℝ) : Prop := Almost (fun t => 200*(b+τ)<firstVal t →
    |quad M a t|≤A*cutoff b τ/b ∧ |cubic M a t|≤A*(cutoff b τ)^2/b)

theorem Family.moments200 (h : Family u (samples R a c b (b+τ)) (A/b) d)
    (hs : unitRows u R a) (hδ : 0<b+τ) (hh : PolynomialRows u R a c b τ M A) :
    Moments200 d M b τ A := by
  intro n
  have h₁ : ∀ᵐ t ∂simplex n 1, 200*(b+τ) < firstVal t →
      |quad M d t| ≤ A*cutoff b τ / b := by
    apply abs_local (quad_test h.tests M n) firstVal_cont
    intro k hk hp hz
    apply tendsto_upper (h.quadratic hs hδ n hk hz M).abs
    exact fun ε he => (hh n k hk hp hz ε he).mono fun _ hi => hi.1
  have h₂ : ∀ᵐ t ∂simplex n 1, 200*(b+τ) < firstVal t →
      |cubic M d t| ≤ A*(cutoff b τ)^2 / b := by
    apply abs_local (cubic_test h.tests M n) firstVal_cont
    intro k hk hp hz
    apply tendsto_upper (h.cubical hs hδ n hk hz M).abs
    exact fun ε he => (hh n k hk hp hz ε he).mono fun _ hi => hi.2
  filter_upwards [h₁,h₂] with t ht hu
  exact fun h => ⟨ht h,hu h⟩
#print axioms Family.moments200
end EHReflect.Limit

namespace EHReflect.Moments.K497
open MeasureTheory Filter Set Topology Limit Completion
open Resolution.ABudgetCalibration (weighted_twice)
variable {a : Parts → ℝ} {M A b τ : ℝ}

theorem signed200 (h : Completion a M b τ A) (hm : Moments200 a M b τ A) :
    Almost (fun t => 200*(b+τ)<firstVal t →
      |error (signed M a) t|≤A*cutoff b τ/b ∧ |error (error (signed M a)) t|≤A*cutoff b τ^2/b) := by
  intro n
  filter_upwards [hm n,simplex_box n (s:=1) le_rfl] with t ht hb
  cases t with
  | nil => simp at hb
  | cons x l =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp hb.2
    intro he
    rw [error_twice h.basic h.symm M hx hl,error_signed h.basic M hx hl]
    simpa only [abs_mul,abs_neg,abs_pow,abs_one,one_pow,one_mul] using ht he

theorem log200_gt : 5 < Real.log 200 := by
  rw [← Real.log_exp 5]
  apply Real.log_lt_log (Real.exp_pos _)
  have h : Real.exp 1 < 11/4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hex : Real.exp (5:ℝ)=Real.exp 1^5 := by simpa only [Nat.cast_ofNat,mul_one] using (Real.exp_nat_mul (1:ℝ) 5)
  rw [hex]
  exact (pow_lt_pow_left₀ h (Real.exp_pos _).le (by decide : 5≠0)).trans (by norm_num : (11/4:ℝ)^5<200)

theorem log_cap200 {s : ℝ} {m : ℕ} (hs : 0<s) (hm : 1≤(2:ℝ)^m*s) :
    Real.log (1/(200*s)) ≤ (7/10:ℝ)*m-5 := by
  have hd : 1/s≤(2:ℝ)^m := (div_le_iff₀ hs).2 hm
  have he := Real.log_le_log (div_pos zero_lt_one hs) hd
  rw [Real.log_pow] at he
  have hlog : Real.log 2 ≤ 7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  rw [Real.log_div one_ne_zero (mul_pos (by norm_num) hs).ne',Real.log_mul (by norm_num : (200:ℝ)≠0) hs.ne',Real.log_one]
  rw [Real.log_div one_ne_zero hs.ne',Real.log_one] at he
  linarith only [he,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m),log200_gt]

def cap200 (A b s : ℝ) (m : ℕ) : ℝ :=
  max 1600 (672+(112/5:ℝ)*m) * (A*s^2/b)

def bad200 (A b s : ℝ) : ℝ := 160000*(A*s^2/b)

theorem head200 (ha : Completion a M b τ A) (hm : Moments200 a M b τ A)
    (hA : 0≤A) (hb : 0<b) (hτ : 0≤τ) (hh : 200*(b+τ)<1)
    {m : ℕ} (hd : 1≤(2:ℝ)^m*(b+τ)) :
    HeadPointwise (error (signed M a)) (200*(b+τ)) (cap200 A b (b+τ) m) (bad200 A b (b+τ)) := by
  let s := b+τ
  let F := A/b
  let C := 4*F*s
  let D := 16*F*s^2
  have hs : 0<s := add_pos_of_pos_of_nonneg hb hτ
  have hF : 0≤F := div_nonneg hA hb.le
  have hC : 0≤C := by dsimp [C];positivity
  have hD : 0≤D := by dsimp [D];positivity
  have hCD : 2*D≤C*(200*s) := by dsimp [C,D]; nlinarith only [mul_nonneg hF (sq_nonneg s)]
  have hdiag : D≤2*C*(200*s) := by dsimp [C,D]; nlinarith only [mul_nonneg hF (sq_nonneg s)]
  have hl := signed200 ha hm
  have h1 : Almost (fun t => 200*s<firstVal t → |error (signed M a) t|≤C) := by
    intro n
    filter_upwards [hl n] with t ht
    intro he
    exact (ht he).1.trans_eq (by dsimp [C,F,s];unfold cutoff;ring)
  have h2 : Almost (fun t => 200*s<firstVal t → |error (error (signed M a)) t|≤D) := by
    intro n
    filter_upwards [hl n] with t ht
    intro he
    exact (ht he).2.trans_eq (by dsimp [D,F,s];unfold cutoff;ring)
  have hglobal : Almost (fun t => |error (signed M a) t|≤2*F) := by
    intro n
    filter_upwards [ha.signed_size.error_bound n,simplex_box n (s:=1) le_rfl] with t ht hg
    exact ht.trans (mul_le_of_le_one_right (by positivity) (hg.2.coord 0).2)
  have hpoint := dmarked_head (signed_all ha.basic M) (signed_sym ha.symm M)
    (show 0<200*s by positivity) hh hF hC hD hCD (show 0≤2*F by positivity) hdiag h1 h2 hglobal
    ha.signed_size.error_bound (weighted_twice (signed_all ha.basic M) hF ha.signed_size)
  have hlog := log_cap200 hs hd
  have hpay : max (2*C*(200*s)) (C*(200*s)+2*D+2*D*Real.log (1/(200*s))) ≤ cap200 A b s m := by
    have hF2 : 0≤F*s^2 := by positivity
    have hpay1 := mul_le_mul_of_nonneg_right (le_max_left (1600:ℝ) (672+112/5*m)) hF2
    have hpay2 := mul_le_mul_of_nonneg_right (le_max_right (1600:ℝ) (672+112/5*m)) hF2
    have hhlog := mul_le_mul_of_nonneg_left hlog (show 0≤32*F*s^2 by positivity)
    unfold cap200
    apply max_le
    · dsimp [C,F] at *
      rw [show A*s^2/b=(A/b)*s^2 by ring]
      nlinarith only [hpay1]
    · dsimp [C,D,F] at *
      rw [show A*s^2/b=(A/b)*s^2 by ring]
      nlinarith only [hpay2,hhlog]
  intro k i hi
  filter_upwards [hpoint k i hi] with t ht
  apply ht.trans
  have he : 4*F*(200*s)^2=bad200 A b s := by unfold bad200;dsimp [F];ring
  rw [he]
  exact add_le_add_right hpay _
#print axioms head200
end EHReflect.Moments.K497
