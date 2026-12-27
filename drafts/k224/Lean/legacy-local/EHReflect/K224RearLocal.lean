import K497LocalActual
import EHReflect.K224DWeighted
import EHReflect.K224OddWeighted
import EHReflect.K224CoupleHarmonic
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Filter Set Topology Limit Completion
open Resolution.ABudgetCalibration (weighted_twice)
variable {a : Parts → ℝ} {M A b τ h C D : ℝ}

-- The cutoff bounds are supplied by the actual localized row transport,
-- not by replacing the older Completion cutoff definition.
theorem rear_local_harmonic (ha : Completion a M b τ A)
    (hA : 0≤A) (hb : 0<b) (hh : 0<h) (hh' : h<1)
    (hC : 0≤C) (hD : 0≤D) (hCD : 2*D≤C*h)
    (hm : Almost (fun t => h<firstVal t →
      |quad M a t|≤C ∧ |cubic M a t|≤D)) :
    ∀ {w : Word}, 0<w.length → 0∉w → Even w.length → ∀ {G : ℕ}, (grade w:ℝ)≤2^G →
    integralMom a w ≤ 2*M-a [1]+3*(grade w:ℝ)^2*((w.length:ℝ)-1)*
       (w.length/2+1+4*(7/10:ℝ)*G)*
       (max (2*C*h) (C*h+2*D+2*D*Real.log (1/h))+4*(A/b)*h^2*(grade w:ℝ)*h) := by
  intro w hlen hpos heven G hgrade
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
  have hw := weighted_interior_harmonic (signed_all ha.basic M) (signed_sym ha.symm M)
    hh.le hh' (show 0≤4*F*h^2 by positivity) hcap hpoint hlen hpos hgrade
  rw [←even_moment ha.basic M hlen heven] at hw
  exact (abs_le.mp hw).2 |> fun H => by linarith only [H]
#print axioms rear_local_harmonic
end EHReflect.Moments.K497
