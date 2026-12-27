import EHReflect.ABudgetPhysical885Pay
import EHReflect.ABudgetOppSplitLimit
noncomputable section
namespace EHReflect.Resolution.K497Integration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open ABudget (forwardBudget)
def b : ℝ := 1/2^108
def d : ℝ := 1/2^110
def τ : ℝ := 1/2^269
def W : ℝ := 2^336
def fineIndex : ℕ := 213^64
def f : ℝ := Path.rad fineIndex
def edge : ℝ := 1/40
def ρ : ℝ := edge/2^30
def A : ℝ := 650
def cap (s : ℝ) (m N : ℕ) : ℝ := (max 1600 (672+112/5*(m:ℝ))+160000*(N:ℝ)*200*s)*A*s^2/b
def coarsePay : ℝ := 9*2^(2*24)*168*(168+1+4*24)*cap (b+2*d) 110 (2^24) + (256/253)*640000*A*b*(2+108)
def finePay : ℝ := A/b*τ*(3+6*269^2)+6*(τ/b)^2*(2^27/b)+W*(4*6^4/120)*((max 1600 (672+112/5*496)+160000*6*200*f)*A*f)+(2/W)*(2^95/b+2)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000

theorem n_ge : 64≤fineIndex := by decide
theorem index497 : 2*fineIndex+2≤2^497 := by decide
theorem index496 : ¬ 2*fineIndex+2≤2^496 := by decide
theorem fine_eq : f = (1:ℝ)/(213:ℝ)^64 := by norm_num [f,fineIndex,Path.rad]
theorem fine_depth : 1≤2^496*f := by rw [fine_eq]; norm_num
theorem fine_pos : 0<f := by rw [fine_eq]; positivity
theorem b_pos : 0<b := by norm_num [b]
theorem d_pos : 0<d := by norm_num [d]
theorem τ_pos : 0<τ := by norm_num [τ]
theorem fine_lt : f≤τ/400 := by rw [fine_eq]; norm_num [τ]
theorem b_lt : b≤ρ/400 := by norm_num [b,ρ,edge]
theorem d_lt : 2*d≤ρ/400 := by norm_num [d,ρ,edge]
theorem coarse_room : b+2*d<1/12 := by norm_num [b,d]
theorem fine_room : f<1/12 := by rw [fine_eq]; norm_num
theorem radius_lower : Four.dy 36≤ρ := by norm_num [Four.dy,ρ,edge]
theorem radius_pos : 0<ρ := by norm_num [ρ,edge]
theorem radius_lt : ρ<1 := by norm_num [ρ,edge]
theorem rear_small : 200*(b+2*d)<1 := by norm_num [b,d]
theorem rear_depth : (1:ℝ)≤2^110*(b+2*d) := by norm_num [b,d]
theorem coarse_safe : coarsePay≤Four.dy 19 := by norm_num [coarsePay,cap,A,b,d,Four.dy,max_def]
theorem fine_safe : finePay≤Four.dy 20*d*(1-3*d) := by rw [finePay,fine_eq]; norm_num [A,b,d,τ,W,Four.dy,max_def]
#print axioms coarse_safe
#print axioms fine_safe
#print axioms index497
end EHReflect.Resolution.K497Integration
