import EHReflect.SeparateConclusion
import EHReflect.FractionRange

/-! One antisymmetric residual at the final scale, with no telescoping over the central widths. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Mirror Weighted

def bump (k : ℕ) (x : ℝ) := approximant k x - sym k x
def slope (k : ℕ) (x : ℝ) := (deriv (approximant k) x + 1 + deriv (approximant k) (1-x))/2

theorem bumpTest (k : ℕ) : ProfileTest (bump k) := by
  have ha := rightRegular k
  have hb := leftRegular k
  refine ⟨(ha.smooth.continuous.sub hb.smooth.continuous).measurable,2,by norm_num,?_⟩
  intro x hx
  exact (abs_sub _ _).trans (by linarith only [ha.bound x hx,hb.bound x hx])

theorem bumpQ (k : ℕ) {l : Parts} (hl : l.sum=1) (ho : Odd l.length) :
    Q (bump k) l = Q (approximant k) l - Four.single l := by
  rw [← symOdd k l hl ho]
  exact diff_sub l _ _ _

theorem bumpDeriv (k : ℕ) (x : ℝ) : HasDerivAt (bump k) (slope k x) x := by
  have hd := (contDiff_infty_iff_deriv.mp (rightRegular k).smooth).1
  have he := (hd x).hasDerivAt.sub (((hd x).hasDerivAt.add (((hasDerivAt_id' x).const_sub (1/2:ℝ)).add
    ((hd (1-x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_sub (1:ℝ))))).const_mul (1/2:ℝ))
  convert he using 1
  unfold slope
  ring

theorem slopeCont (k : ℕ) : Continuous (slope k) := by
  have hd := (contDiff_infty_iff_deriv.mp (rightRegular k).smooth).2.continuous
  exact ((hd.add continuous_const).add (hd.comp (continuous_const.sub continuous_id'))).div_const _

theorem slopeBound (k : ℕ) (x : ℝ) : |slope k x| ≤ 5 := by
  obtain ⟨hu,hv⟩ := abs_le.mp (profileSlope k x)
  obtain ⟨ha,hb⟩ := abs_le.mp (profileSlope k (1-x))
  unfold slope
  apply abs_le.mpr
  constructor <;> linarith only [hu,hv,ha,hb]

theorem bumpZero (k : ℕ) : Fractional.Inside (bump k) (3*Four.width k) := by
  have hw := Four.width_pos k
  intro x hx
  unfold bump sym Mirror.dual approximant
  rcases lt_abs.mp hx with h|h
  · rw [profile_zero hw (by linarith only [hw,h]),profile_linear hw (by linarith only [h])]
    ring
  · rw [profile_linear hw (by linarith only [h]),profile_zero hw (by linarith only [h,hw])]
    ring

theorem slopeZero (k : ℕ) : Fractional.Inside (slope k) (3*Four.width k) := by
  intro x hx
  have hc : Continuous (fun z : ℝ => |2*z-1|) := by fun_prop
  have he : bump k =ᶠ[𝓝 x] (fun _ => 0) :=
    (hc.continuousAt.eventually (lt_mem_nhds hx)).mono (fun z hz => bumpZero k z hz)
  rw [← (bumpDeriv k x).deriv,he.deriv_eq,deriv_const]

#print axioms bumpTest
#print axioms bumpQ
#print axioms bumpDeriv
#print axioms slopeCont
#print axioms slopeBound
#print axioms bumpZero
#print axioms slopeZero

end EHReflect.Resolution.Beta
