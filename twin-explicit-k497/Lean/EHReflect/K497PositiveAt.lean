import EHReflect.K497ForwardAt
import K497PositiveFine
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
namespace EHReflect.Resolution.K497Integration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open ABudget (forwardBudget)
open EHReflect.Moments.K497 (total200 cap200 bad200)
variable {v : Ultrafilter ℕ} {S : ℕ → ℕ} {s : Bool} {a c : Parts → ℝ}

theorem exactFineAt (hS : Tendsto S v atTop)
    (hc : FrontAt v S s f A c)
    (h : Fixed v (fun i => (board (S i)).front s) first last f 0 (common v S f) A) :
    productMass c 2≤fineCost := by
  have hp := Board.front_basic (E:=fun i => board (S i)) hS s
  have hδ : 0<f+0 := by simpa using fine_pos
  have hm := (show Family v (samples (fun i => (board (S i)).front s) first last f (f+0)) (A/f) c by simpa using hc.family).moments200 hp.unit hδ h.poly
  have hx := K497.fineThird497 (D:=496) fine_pos (show 200*f<1 by rw [fine_eq];norm_num)
    (by norm_num [A]) fine_depth hc.done hm hc.missing
  apply hx.trans_eq
  unfold fineCost total200 cap200 bad200
  norm_num
  field_simp [fine_pos.ne']
  ring

theorem exactRearAt (hS : Tendsto S v atTop) (ha : FrontAt v S s b A a)
    (hc : RearAt v S s b d A c)
    (h : Fixed v (fun i => (board (S i)).switched d) (choice s) (choice (!s))
      b (2*d) (common v S b) A)
    (hpay : (∫ l,a l ∂simplex 2 1)/switchWindow d≤Four.dy 20)
    {w : Word} (hlen : 0<w.length) (hpos : 0∉w) (ho : Even w.length)
    (hu : Up 2 (grade w:ℝ) 24) (hr : w.length≤168) :
    integralMom c w≤Four.dy 18 := by
  have hp := Board.switch_basic (E:=fun i => board (S i)) hS s d_pos (by norm_num [d])
  have hm := hc.family.moments200 hp.unit (by linarith [b_pos,d_pos] : 0<b+2*d) h.poly
  have hx := K497.joinedPositive497 (D:=110) (G:=24) (r:=168) b_pos (by norm_num [b]) d_pos (by norm_num [d])
    rear_depth rear_small (by norm_num [A]) ha.done (hc.link a ha) hc.done hm hlen hpos ho hu hr
  have ht : Real.log (1/b)≤108 := by
    rw [show (1/b:ℝ)=2^108 by norm_num [b],Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hE := mul_le_mul_of_nonneg_left (add_le_add_left ht 2)
    (show 0≤(256/253:ℝ)*forwardBudget A*b by norm_num [forwardBudget,A,b])
  have hodd := mul_le_mul_of_nonneg_left hpay (by norm_num : (0:ℝ)≤2)
  rw [← mul_div_assoc] at hodd
  have he : 9*(2:ℝ)^(2*24)*(168:ℝ)*(168+1+4*(24:ℝ))*total200 A b (b+2*d) 110 (2^24) +
      (256/253)*forwardBudget A*b*(2+Real.log (1/b))≤coarsePay := by
    refine (add_le_add_left hE _).trans_eq ?_
    unfold coarsePay cap total200 cap200 bad200 forwardBudget
    norm_num
    ring
  refine hx.trans ((add_le_add he hodd).trans ?_)
  calc
    _ ≤ Four.dy 19+2*Four.dy 20 := add_le_add_right coarse_safe _
    _ = Four.dy 18 := by norm_num [Four.dy]

#print axioms exactFineAt
#print axioms exactRearAt
end EHReflect.Resolution.K497Integration
