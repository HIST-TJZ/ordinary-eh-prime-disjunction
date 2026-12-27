import EHReflect.K497RealRows
import EHReflect.ThinPoint
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
namespace EHReflect.Resolution.K497Integration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open Support Opposite
open Thin (capped_sum)
variable {v : Ultrafilter ℕ} {S : ℕ → ℕ} {s : Bool} {a c : Parts → ℝ}

def fineCost : ℝ := (4*6^4/120)*((max 1600 (672+112/5*496)+160000*6*200*f)*A*f)

theorem forwardAt (hS : Tendsto S v atTop)
    (ha : FrontAt v S s b A a) (hc : FrontAt v S s f A c)
    (fineBound : productMass c 2≤fineCost)
    (hsmall : ∀ᶠ i in (v : Filter ℕ), ((board (S i)).front s).eval
      ((tiny τ).indicator (Opposite.wide b))≤6*(τ/b)^2*(2^27/b))
    (hfourth : ∀ᶠ i in (v : Filter ℕ), ((board (S i)).front s).eval
       (Thin.earned b τ (τ/400))≤2^95/b+2) :
    (∫ l,a l ∂simplex 2 1) / switchWindow d ≤ Four.dy 20 := by
  have hb : 0<b := b_pos
  have ht : 0<τ := τ_pos
  have hW : 0<W := by norm_num [W]
  have hd' : d≤1/12 := by norm_num [d]
  have hp := Board.front_basic (E:=fun i => board (S i)) hS s
  have hcap : 50*b*Four.rankFactor 2≤1 := by norm_num [b,Four.rankFactor]
  have hfCap : 50*f*Four.rankFactor 2≤1 := by rw [fine_eq]; norm_num [Four.rankFactor]
  have h₁ := ha.family.exact hp.unit hb hcap _ (clip_cont τ)
  have h₂ := hc.family.product hp.unit fine_pos hfCap
  have h₃ := ((h₂.const_mul W).add_const ((2/W)*(2^95/b+2))).const_add (6*(τ/b)^2*(2^27/b))
  have hlimit : (∫ l,a l*clip τ l ∂simplex 2 1) ≤
      6*(τ/b)^2*(2^27/b)+(W*fineCost+(2/W)*(2^95/b+2)) := by
    refine (le_of_tendsto_of_tendsto h₁ h₃ ?_).trans
      (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left fineBound hW.le) _) _)
    filter_upwards [hp.pos,hp.unit 1 one_pos,hsmall,hfourth] with i hi hj hk hl
    exact (capped_sum hi hj fine_pos (fine_lt.trans (by norm_num [τ]))
      (by norm_num [τ]) ht (by positivity : 0<τ/400)
      (by norm_num [τ] : τ/400≤1) (by norm_num [τ] : 4*(τ/400)≤τ) hW b).trans
      (add_le_add hk (add_le_add_left (mul_le_mul_of_nonneg_left hl (by positivity)) _))
  have hface := truncate ha.done.basic ha.family.bounds ht (by norm_num [τ])
  have hlog : Real.log (1/τ)≤269 := by
    rw [show (1/τ:ℝ)=2^269 by norm_num [τ],Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hlog0 : 0≤Real.log (1/τ) := Real.log_nonneg (by norm_num [τ])
  have hf : faceCost (A/b) τ≤A/b*τ*(3+6*269^2) := by
    unfold faceCost
    have hsq : Real.log (1/τ)^2≤(269:ℝ)^2 := pow_le_pow_left₀ hlog0 hlog 2
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ)≤3))
      (by norm_num [A,b,τ] : 0≤A/b*(2*τ))
    nlinarith only [h]
  apply (div_le_iff₀ (switchWindow_bounds d_pos hd').1).mpr
  have htotal := hface.trans (add_le_add hf hlimit)
  have hsafe := fine_safe
  unfold finePay at hsafe
  unfold fineCost at htotal
  have htot : (∫ l,a l ∂simplex 2 1)≤Four.dy 20*d*(1-3*d) := by linarith only [htotal,hsafe]
  simpa only [switchWindow,mul_assoc] using htot
#print axioms forwardAt
end EHReflect.Resolution.K497Integration
