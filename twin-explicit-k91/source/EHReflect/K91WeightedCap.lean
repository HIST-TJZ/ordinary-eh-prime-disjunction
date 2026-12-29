import EHReflect.K224RearCap
import EHReflect.K91PaidExpWeighted
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Filter Set Topology Limit Completion Coupled
open Resolution.ABudgetCalibration (weighted_twice)
variable {a : Parts → ℝ} {M A b τ h C D : ℝ}

theorem weighted_signed91 (ha : Completion a M b τ A)
    (hA : 0≤A) (hb : 0<b) (hh : 0<h) (hh' : h<1)
    (hC : 0≤C) (hD : 0≤D) (hCD : 2*D≤C*h)
    (hm : Almost (fun t => h<firstVal t →
      |quad M a t|≤C ∧ |cubic M a t|≤D)) (N : ℕ) :
    Bounded (integralMom (error (signed M a))) N
      ((N:ℝ)*(max (2*C*h) (C*h+2*D+2*D*Real.log (1/h))+4*(A/b)*h^2*(N:ℝ)*h)) 0 := by
  let F := A/b
  have hF : 0≤F := div_nonneg hA hb.le
  have hsigned : Almost (fun t => h<firstVal t →
       |error (signed M a) t|≤C ∧ |error (error (signed M a)) t|≤D) := by
    intro n
    filter_upwards [hm n,simplex_box n (s:=1) le_rfl] with t ht hb
    cases t with
    | nil => simp at hb
    | cons x l =>
      obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp hb.2
      intro he
      rw [error_twice ha.basic ha.symm M hx hl,error_signed ha.basic M hx hl]
      simpa only [abs_mul,abs_neg,abs_pow,abs_one,one_pow,one_mul] using ht he
  have h1 : Almost (fun t => h<firstVal t → |error (signed M a) t|≤C) := by
    intro n
    filter_upwards [hsigned n] with t ht
    exact fun he => (ht he).1
  have h2 : Almost (fun t => h<firstVal t → |error (error (signed M a)) t|≤D) := by
    intro n
    filter_upwards [hsigned n] with t ht
    exact fun he => (ht he).2
  have hg : Almost (fun t => |error (signed M a) t|≤2*F) := by
    intro n
    filter_upwards [ha.signed_size.error_bound n,simplex_box n (s:=1) le_rfl] with t ht hg
    exact ht.trans (mul_le_of_le_one_right (by positivity) (hg.2.coord 0).2)
  have hdiag : D≤2*C*h := by nlinarith only [hCD,hD]
  have hpoint := dmarked_head (signed_all ha.basic M) (signed_sym ha.symm M)
    hh hh' hF hC hD hCD (show 0≤2*F by positivity) hdiag h1 h2 hg
    ha.signed_size.error_bound (weighted_twice (signed_all ha.basic M) hF ha.signed_size)
  have hch : 0 ≤ 2*C*h := mul_nonneg (mul_nonneg (by norm_num) hC) hh.le
  have hcap := le_trans hch (le_max_left (2*C*h) (C*h+2*D+2*D*Real.log (1/h)))
  exact weighted_first (signed_all ha.basic M).error_all hh.le hh' (show 0≤4*F*h^2 by positivity) hcap hpoint N

theorem weighted_cap91 (ha : Completion a M b τ A)
    {s c H L : ℝ}
    (hA : 0≤A) (hb : 0<b) (hs : 0<s) (hc : 0≤c)
    (hH : 0<H) (hroom : H*s<1) (hcH : 2*c≤H)
    (hlog : Real.log (1/(H*s))≤L)
    (hm : Almost (fun t => H*s<firstVal t →
      |quad M a t|≤A*c*s/b ∧ |cubic M a t|≤A*c^2*s^2/b)) (N : ℕ) :
    Bounded (integralMom (error (signed M a))) N
      ((N:ℝ)*((A*s^2/b)*max (2*c*H) (c*H+2*c^2*(1+L))+
        (A*s^2/b)*(4*H^3*s)*(N:ℝ))) 0 := by
  let F := A*s^2/b
  have hF : 0≤F := by dsimp [F]; positivity
  have hC : 0≤A*c*s/b := by positivity
  have hD : 0≤A*c^2*s^2/b := by positivity
  have hCD : 2*(A*c^2*s^2/b) ≤ (A*c*s/b)*(H*s) := by
    calc
      _ = 2*F*c^2 := by dsimp [F]; ring
      _ ≤ F*c*H := by nlinarith only [mul_le_mul_of_nonneg_left hcH (show 0≤F*c by positivity)]
      _ = _ := by dsimp [F]; ring
  have hw := weighted_signed91 ha hA hb (show 0<H*s by positivity) hroom hC hD hCD hm N
  have hl := mul_le_mul_of_nonneg_left hlog (show 0≤2*F*c*c by positivity)
  have hmax : max (2*(A*c*s/b)*(H*s))
      ((A*c*s/b)*(H*s)+2*(A*c^2*s^2/b)+2*(A*c^2*s^2/b)*Real.log (1/(H*s))) ≤
      F*max (2*c*H) (c*H+2*c^2*(1+L)) := by
    apply max_le
    · have he : 2*(A*c*s/b)*(H*s)=F*(2*c*H) := by dsimp [F]; ring
      rw [he]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hF
    · have he : (A*c*s/b)*(H*s)+2*(A*c^2*s^2/b)+2*(A*c^2*s^2/b)*Real.log (1/(H*s))=
        F*c*H+2*F*c*c+2*F*c*c*Real.log (1/(H*s)) := by dsimp [F]; ring
      rw [he]
      have hh : F*c*H+2*F*c*c+2*F*c*c*Real.log (1/(H*s)) ≤ F*(c*H+2*c^2*(1+L)) := by
        linarith only [hl]
      exact hh.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hF)
  have hbad : 4*(A/b)*(H*s)^2*(N:ℝ)*(H*s)=F*(4*H^3*s)*(N:ℝ) := by dsimp [F]; ring
  intro l r p hg
  refine (hw l r p hg).trans ?_
  simp only [zero_mul,add_zero]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [hbad]
  exact add_le_add_right hmax _
#print axioms weighted_cap91
end EHReflect.Moments.K497
