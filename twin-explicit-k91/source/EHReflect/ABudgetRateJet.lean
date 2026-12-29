import EHReflect.ABudgetLowDerivative
import EHReflect.ShortPrice
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology Set Leibniz Arithmetic Short
open scoped ContDiff

theorem transitionD_left (n : ℕ) (x : ℝ) (hx : x<0) : D n Real.smoothTransition x=0 := by
  induction n generalizing x with
  | zero => exact Real.smoothTransition.zero_of_nonpos hx.le
  | succ n ih =>
    have hEq : (fun y : ℝ => (0:ℝ)) =ᶠ[𝓝 x] D n Real.smoothTransition := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact (ih y hy).symm
    have hd := (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hEq.symm
    exact (localSmoothTower n x).unique hd

theorem transitionD_right (n : ℕ) (x : ℝ) (hx : 1<x) : D (n+1) Real.smoothTransition x=0 := by
  rw [transition_reflected n x,transitionD_left (n+1) (1-x) (by linarith),mul_zero]

theorem firstGlobal3 (x : ℝ) : |D 1 Real.smoothTransition x|≤3 := by
  rcases lt_or_ge x 0 with h|h
  · rw [transitionD_left 1 x h,abs_zero]; norm_num
  rcases le_or_gt x 1 with h'|h'
  · exact firstDerivative3 x ⟨h,h'⟩
  · rw [transitionD_right 0 x h',abs_zero];norm_num

theorem secondGlobal13 (x : ℝ) : |D 2 Real.smoothTransition x|≤13 := by
  rcases lt_or_ge x 0 with h|h
  · rw [transitionD_left 2 x h,abs_zero]; norm_num
  rcases le_or_gt x 1 with h'|h'
  · exact secondDerivative13 x ⟨h,h'⟩
  · rw [transitionD_right 1 x h',abs_zero];norm_num

def revFirst (j : ℕ) (x : ℝ) :=
  2*j*(2*x)^(j-1)*Real.smoothTransition (3-4*x) -
    4*(2*x)^j*D 1 Real.smoothTransition (3-4*x)
def revSecond (j : ℕ) (x : ℝ) :=
  4*j*(j-1)*(2*x)^(j-2)*Real.smoothTransition (3-4*x) -
    16*j*(2*x)^(j-1)*D 1 Real.smoothTransition (3-4*x) +
    16*(2*x)^j*D 2 Real.smoothTransition (3-4*x)

theorem revFirst_deriv {j : ℕ} (hj : j=2 ∨ j=3) (x : ℝ) :
    HasDerivAt (reversePower j) (revFirst j x) x := by
  have h1 := (hasDerivAt_id' x).const_mul (2:ℝ)
  have h2 := (hasDerivAt_const x (3:ℝ)).sub ((hasDerivAt_id' x).const_mul (4:ℝ))
  have h3 := (localSmoothTower 0 (3-4*x)).comp x h2
  have h := (h1.pow j).mul h3
  change HasDerivAt (fun x => (2*x)^j*Real.smoothTransition (3-4*x)) _ x at h
  rw [show reversePower j = (fun x => (2*x)^j*Real.smoothTransition (3-4*x)) from funext fun x => by unfold reversePower clipTail; congr 1; ring]
  convert h using 1
  rcases hj with rfl|rfl <;> norm_num [revFirst,Leibniz.D] <;> ring

theorem revSecond_deriv {j : ℕ} (hj : j=2 ∨ j=3) (x : ℝ) :
    HasDerivAt (revFirst j) (revSecond j x) x := by
  have h1 := (hasDerivAt_id' x).const_mul (2:ℝ)
  have h2 := (hasDerivAt_const x (3:ℝ)).sub ((hasDerivAt_id' x).const_mul (4:ℝ))
  have h3 := (localSmoothTower 0 (3-4*x)).comp x h2
  have h4 := (localSmoothTower 1 (3-4*x)).comp x h2
  have hL := ((((h1.pow (j-1)).const_mul (2*(j:ℝ)))).mul h3)
  have hR := (((h1.pow j).const_mul 4).mul h4)
  have h := hL.sub hR
  change HasDerivAt (revFirst j) _ x at h
  convert h using 1
  rcases hj with rfl|rfl <;> norm_num [revSecond,Leibniz.D] <;> ring

theorem revSecond_cont (j : ℕ) : Continuous (revSecond j) := by
  unfold revSecond
  have h0 := Real.smoothTransition.continuous
  have h1 := continuousD localSmoothTower 1
  have h2 := continuousD localSmoothTower 2
  fun_prop

theorem revBound {j : ℕ} (hj : j=2 ∨ j=3) (x : ℝ) (hx : 0≤x) :
    |reversePower j x|≤1100 ∧ |revFirst j x|≤1100 ∧ |revSecond j x|≤1100 := by
  rcases le_or_gt x (3/4) with h|h
  · let t:=2*x
    let z:=3-4*x
    have ht : 0≤t := by dsimp [t]; positivity
    have ht' : t≤3/2 := by dsimp [t]; linarith
    have h0 : |Real.smoothTransition z|≤1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg z)]
      exact Real.smoothTransition.le_one z
    have h1 := firstGlobal3 z
    have h2 := secondGlobal13 z
    have hpow (n : ℕ) : |t^n|≤(3/2:ℝ)^n := by
      rw [abs_of_nonneg (pow_nonneg ht _)]
      exact pow_le_pow_left₀ ht ht' n
    have bound (v C : ℝ) (n : ℕ) (hc : 0≤C) (k : ℝ) (hv : |v|≤k) :
        |C*t^n*v| ≤ C*(3/2)^n*k := by
      rw [abs_mul,abs_mul,abs_of_nonneg hc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hpow n) hc) hv (abs_nonneg _) (by positivity)
    have b0 := bound (Real.smoothTransition z) 1 j (by norm_num) 1 h0
    have b1a := bound (Real.smoothTransition z) (2*(j:ℝ)) (j-1) (by positivity) 1 h0
    have b1b := bound (D 1 Real.smoothTransition z) 4 j (by norm_num) 3 h1
    have b2a := bound (Real.smoothTransition z) (4*(j:ℝ)*(j-1)) (j-2)
      (by rcases hj with rfl|rfl <;> norm_num) 1 h0
    have b2b := bound (D 1 Real.smoothTransition z) (16*(j:ℝ)) (j-1) (by positivity) 3 h1
    have b2c := bound (D 2 Real.smoothTransition z) 16 j (by norm_num) 13 h2
    have b0' : |reversePower j x|≤(3/2:ℝ)^j := by
      unfold reversePower clipTail
      rw [show 3-2*(2*x)=3-4*x by ring]
      simpa only [one_mul,mul_one,t,z] using b0
    have b1' : |revFirst j x|≤2*j*(3/2:ℝ)^(j-1)+4*(3/2:ℝ)^j*3 := by
      unfold revFirst
      refine (abs_sub _ _).trans ?_
      simpa only [t,z,mul_one] using add_le_add b1a b1b
    have b2' : |revSecond j x|≤4*j*(j-1)*(3/2:ℝ)^(j-2)+
        16*j*(3/2:ℝ)^(j-1)*3+16*(3/2:ℝ)^j*13 := by
      unfold revSecond
      refine ((abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)).trans ?_
      simpa only [t,z,mul_one] using add_le_add (add_le_add b2a b2b) b2c
    rcases hj with rfl|rfl <;> exact ⟨b0'.trans (by norm_num),b1'.trans (by norm_num),b2'.trans (by norm_num)⟩
  · have hz : 3-4*x<0 := by linarith
    have h0 := Real.smoothTransition.zero_of_nonpos hz.le
    have h1 := transitionD_left 1 _ hz
    have h2 := transitionD_left 2 _ hz
    norm_num [reversePower,clipTail,show 3-2*(2*x)=3-4*x by ring,h0,revFirst,revSecond,h1,h2]

theorem reverseSmooth1100 {j : ℕ} (hj : j=2 ∨ j=3) : SmoothCost 2 1100 (reversePower j) := by
  refine ⟨fun x hx => (revBound hj x hx).1,revFirst j,revFirst_deriv hj,
    fun x hx => (revBound hj x hx).2.1,revSecond j,revSecond_deriv hj,revSecond_cont j,?_⟩
  intro x hx
  exact (revBound hj x hx).2.2
#print axioms reverseSmooth1100
end EHReflect.Resolution.ABudget
