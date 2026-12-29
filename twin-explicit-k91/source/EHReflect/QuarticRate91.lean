import EHReflect.QuarticPhysical91
import EHReflect.MovingLimit224
noncomputable section
namespace EHReflect.Arithmetic.Quartic91
open Short Limit Filter Topology MeasureTheory
open DirectMark224

def w (h : ℝ) := h/1250
def lam0 : ℝ := 441/1000
def lam1 (h : ℝ) := 9815/(h*Real.sqrt h)

theorem wpos {h : ℝ} (hh : 0<h) : 0<w h := by unfold w;positivity
theorem lam0pos : 0<lam0 := by norm_num [lam0]
theorem lam1pos {h : ℝ} (hh : 0<h) : 0<lam1 h := by unfold lam1;positivity

theorem rate_scaling {h : ℝ} (hh : 0<h) :
    rate (w h) lam0 (lam1 h) (246/h) (97300000/h^3) =
      rate (1/1250) lam0 9815 246 97300000/h := by
  have hs := Real.sqrt_pos.2 hh
  have hsq := Real.sq_sqrt hh.le
  unfold rate w lam1
  have hsr : Real.sqrt (h/1250)=Real.sqrt h*Real.sqrt (1/1250) := by
    rw [show h/1250=h*(1/1250) by ring,Real.sqrt_mul hh.le]
  rw [hsr]
  rw [← hsq,Real.sqrt_sq hs.le]
  field_simp [hs.ne',lam0]
  <;> ring_nf
  rw [show Real.sqrt h ^ 3=Real.sqrt h*h by rw [pow_succ,hsq,mul_comm]]
  ring

theorem rate_number : (27/20)*rate (1/1250) lam0 9815 246 97300000<1510 := by
  have hs : Real.sqrt (1/1250:ℝ)≤282843/10000000 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  unfold rate lam0
  nlinarith only [hs]

theorem rate_bound {h : ℝ} (hh : 0<h) :
    (27/20)*rate (w h) lam0 (lam1 h) (246/h) (97300000/h^3)<1510/h := by
  rw [rate_scaling hh,← mul_div_assoc]
  exact div_lt_div_of_pos_right rate_number hh

theorem room_number : 3*(2*L+1/1250+1)<92/10 := by norm_num [L,c,a,ell]

theorem rate_support {h b δ loss : ℝ} (hh : 0<h) (hroom : 2*b+loss+δ≤h) :
    w h+2*(L*h)+2*b+loss+δ< (2*L+1/1250+1+1/10000)*h := by
  unfold w
  nlinarith only [hh,hroom]

#print axioms rate_bound
end EHReflect.Arithmetic.Quartic91
