import K497BadMass
import EHReflect.CoupleInterior
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Filter Set Topology intervalIntegral

theorem side_bound_first {f : Parts → ℝ} {C : ℝ → ℝ}
    (he : Almost (fun t => |f t| ≤ C (firstVal t))) :
    AlmostTwo (fun t => |side f t| ≤ 2*C (firstVal t)*secondVal t) := by
  intro n
  filter_upwards [he (n+1),first_pair_good n,
    ae_fork (show 1 ≤ n+1 by omega) zero_le_one le_rfl (he (n+2))] with t ht hp ha
  have ha' : ∀ᵐ u ∂volume.restrict (Ioc 0 (secondVal t)), |f (fork 1 u t)| ≤ C (firstVal t) := by
    filter_upwards [ha] with u hu
    rwa [fork_one_first hp.1] at hu
  have hbranch : |branch 1 f t| ≤ C (firstVal t) * secondVal t := integral_limit_ae hp.2.2.2.le ha'
  have hmark : |mark 1 f t| ≤ secondVal t * C (firstVal t) := by
    rw [mark,abs_mul,abs_of_pos (show 0 < t.getD 1 0 from hp.2.2.2)]
    exact mul_le_mul_of_nonneg_left ht hp.2.2.2.le
  exact (abs_sub _ _).trans (by linarith only [hbranch,hmark])

theorem barrier_upper {C D h x : ℝ} (hh : 0<h) (hh' : h≤1) (hC : 0≤C) (hD : 0≤D)
    (hx : x≤1) : barrier C D h x≤2*C*h+2*D*Real.log (1/h) := by
  have hlog : 0≤Real.log (1/h) := Real.log_nonneg ((le_div_iff₀ hh).2 (by simpa using hh'))
  rcases le_total x h with ht|ht
  · rw [barrier_low ht]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · rw [barrier_high ht,Real.log_div one_ne_zero hh.ne',Real.log_one,zero_sub]
    have he := Real.log_le_log (hh.trans_le ht) hx
    rw [Real.log_one] at he
    linarith only [mul_nonpos_of_nonneg_of_nonpos hD he]

def HeadPointwise (f : Parts → ℝ) (h C B : ℝ) : Prop :=
  ∀ k i, i≤k → ∀ᵐ t ∂simplex k 1, |defect i f t|≤C+B*smallHead h t

theorem marked_head {f : Parts → ℝ} {F C D h G : ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (hh : 0<h) (hh' : h<1) (hF : 0≤F) (hC : 0≤C) (hD : 0≤D) (hCD : 2*D≤C*h)
    (hG : 0≤G) (hdiag : D≤2*C*h)
    (hfirst : Almost (fun t => h<firstVal t → |error f t|≤C))
    (hsecond : Almost (fun t => h<firstVal t → |error (error f) t|≤D))
    (hglobal : Almost (fun t => |error f t|≤G))
    (hweighted : Almost (fun t => |error f t|≤2*F*firstVal t))
    (hweighted2 : Almost (fun t => |error (error f) t|≤3*F*(firstVal t)^2)) :
    HeadPointwise (error f) h (2*C*h+2*D*Real.log (1/h)) (4*F*h^2) := by
  have hlog : 0≤Real.log (1/h) := Real.log_nonneg ((le_div_iff₀ hh).2 (by simpa using hh'.le))
  have hcap : 0≤2*C*h+2*D*Real.log (1/h) := by positivity
  have hgood := barrier_bound hf hs hh hh'.le hC hD hCD hG hfirst hsecond hglobal
  have hraw := side_bound_first hweighted
  have hboth : AlmostTwo (fun t => |side (error f) t|≤
      (2*C*h+2*D*Real.log (1/h))+(4*F*h^2)*smallHead h t) := by
    intro k
    filter_upwards [hgood k,hraw k,first_pair_good k] with t ht hr hg
    by_cases hmax : h<max (firstVal t) (secondVal t)
    · have hb := barrier_upper hh hh'.le hC hD
        ((min_le_left (firstVal t) (secondVal t)).trans (hg.2.1.coord 0).2)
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
    filter_upwards [hsecond k,hweighted2 k,simplex_box k (s:=1) le_rfl] with t ht hr hg
    change |error (error f) t|≤_
    by_cases hyt : h<firstVal t
    · unfold smallHead
      rw [if_neg (not_le.mpr hyt),mul_zero,add_zero]
      exact (ht hyt).trans (hdiag.trans (le_add_of_nonneg_right (by positivity)))
    · have hsq := pow_le_pow_left₀ ((hg.2.coord 0).1) (le_of_not_gt hyt) 2
      change (firstVal t)^2≤h^2 at hsq
      unfold smallHead
      rw [if_pos (le_of_not_gt hyt),mul_one]
      exact hr.trans (by nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0≤3*F by positivity),mul_nonneg hF (sq_nonneg h),hcap])
  | succ i =>
    cases k with
    | zero => omega
    | succ k =>
      filter_upwards [ae_hold (show i≤k by omega) zero_le_one le_rfl (hboth k),simplex_ae (k+1) 1] with t ht h
      rw [held_side (error_tail hs) (show i+1<t.length by omega)] at ht
      have he : firstVal (hold i t)=firstVal t := by simp [hold,firstVal]
      unfold smallHead at ht ⊢
      rwa [he] at ht

#print axioms marked_head
end EHReflect.Moments.K497
