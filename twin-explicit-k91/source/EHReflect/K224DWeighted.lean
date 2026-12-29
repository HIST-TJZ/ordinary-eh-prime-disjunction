import K497Weighted
import K497DContract
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Filter Set Topology intervalIntegral

theorem dmarked_head_split {f : Parts → ℝ} {F C D h G : ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (hh : 0<h) (hh' : h<1) (hF : 0≤F) (hC : 0≤C) (hD : 0≤D) (hCD : 2*D≤C*h)
    (hG : 0≤G) (hdiag : D≤2*C*h)
    (hfirst : Almost (fun t => h<firstVal t → |error f t|≤C))
    (hsecond : Almost (fun t => h<firstVal t → |error (error f) t|≤D))
    (hglobal : Almost (fun t => |error f t|≤G))
    (hweighted : Almost (fun t => |error f t|≤2*F*firstVal t))
    (hweighted2 : Almost (fun t => |error (error f) t|≤3*F*(firstVal t)^2)) :
    ∀ k i, i≤k → ∀ᵐ t ∂simplex k 1, |defect i (error f) t| ≤ (if i=0 then D else max (2*C*h) (C*h+2*D+2*D*Real.log (1/h)))+(4*F*h^2)*smallHead h t := by
  have hlog : 0≤Real.log (1/h) := Real.log_nonneg ((le_div_iff₀ hh).2 (by simpa using hh'.le))
  have hcap : 0≤max (2*C*h) (C*h+2*D+2*D*Real.log (1/h)) :=
    (show 0≤2*C*h by positivity).trans (le_max_left _ _)
  have hgood := dbarrier_bound_actual hf hs hh hh'.le hC hD hCD hG hfirst hsecond hglobal
  have hraw := side_bound_first hweighted
  have hboth : AlmostTwo (fun t => |side (error f) t|≤
      (max (2*C*h) (C*h+2*D+2*D*Real.log (1/h)))+(4*F*h^2)*smallHead h t) := by
    intro k
    filter_upwards [hgood k,hraw k,first_pair_good k] with t ht hr hg
    by_cases hmax : h<max (firstVal t) (secondVal t)
    · have hb := dbarrier_bound hC hD hh (le_min hg.2.2.1.le hg.2.2.2.le)
        ((min_le_left (firstVal t) (secondVal t)).trans (hg.2.1.coord 0).2) hh'.le
      rw [← Real.log_div one_ne_zero hh.ne'] at hb
      exact ((ht hmax).trans (by simpa only [add_zero] using hb)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (smallHead_nn _ _)))
    · have hy : firstVal t≤h := (le_max_left _ _).trans (le_of_not_gt hmax)
      have hx : secondVal t≤h := (le_max_right _ _).trans (le_of_not_gt hmax)
      have hprod := mul_le_mul hy hx hg.2.2.2.le hh.le
      unfold smallHead
      rw [if_pos hy,mul_one]
      exact hr.trans (by nlinarith only [mul_le_mul_of_nonneg_left hprod (show 0≤4*F by positivity),hcap])
  intro k i hi
  cases i with
  | zero =>
    simp only [if_pos rfl]
    filter_upwards [hsecond k,hweighted2 k,simplex_box k (s:=1) le_rfl] with t ht hr hg
    change |error (error f) t|≤_
    by_cases hyt : h<firstVal t
    · unfold smallHead
      rw [if_neg (not_le.mpr hyt),mul_zero,add_zero]
      exact ht hyt
    · have hsq := pow_le_pow_left₀ ((hg.2.coord 0).1) (le_of_not_gt hyt) 2
      change (firstVal t)^2≤h^2 at hsq
      unfold smallHead
      rw [if_pos (le_of_not_gt hyt),mul_one]
      simp only [if_true]
      exact hr.trans (by nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0≤3*F by positivity),mul_nonneg hF (sq_nonneg h),hD])
  | succ i =>
    simp only [Nat.succ_ne_zero, if_false]
    cases k with
    | zero => omega
    | succ k =>
      filter_upwards [ae_hold (show i≤k by omega) zero_le_one le_rfl (hboth k),simplex_ae (k+1) 1] with t ht h
      rw [held_side (error_tail hs) (show i+1<t.length by omega)] at ht
      have he : firstVal (hold i t)=firstVal t := by simp [hold,firstVal]
      unfold smallHead at ht ⊢
      rwa [he] at ht

#print axioms dmarked_head_split
end EHReflect.Moments.K497
