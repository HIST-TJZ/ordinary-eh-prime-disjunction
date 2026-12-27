import EHReflect.K91ThirdRecurrence
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

def depthMean : ℕ→ℝ
  | 0 => 0
  | n+1 => depthMean n + 1/((n:ℝ)+2)

def depthSq : ℕ→ℝ
  | 0 => 0
  | n+1 => depthSq n + (2*depthMean n+1)/((n:ℝ)+2)

theorem depthMean_nn (n : ℕ) : 0≤depthMean n := by
  induction n with
  | zero => norm_num [depthMean,depthSq]
  | succ n ih => simp only [depthMean]; positivity

theorem depthSq_nn (n : ℕ) : 0≤depthSq n := by
  induction n with
  | zero => norm_num [depthMean,depthSq]
  | succ n ih => simp only [depthSq]; have := depthMean_nn n; positivity

theorem depthSq_bound (n : ℕ) : depthSq n≤depthMean n^2+depthMean n := by
  induction n with
  | zero => norm_num [depthSq,depthMean]
  | succ n ih => 
    simp only [depthSq,depthMean]
    have hp : 0< (n:ℝ)+2 := by positivity
    have he : (2*depthMean n+1)/((n:ℝ)+2)=(2*depthMean n+1)*(1/((n:ℝ)+2)) := by ring
    rw [he]
    nlinarith only [ih,sq_nonneg (1/((n:ℝ)+2))]

theorem depthMean_sum (n : ℕ) : (∑ j∈range n, depthMean j) = ((n:ℝ)+1)*depthMean n-n := by
  induction n with
  | zero => norm_num [depthMean]
  | succ n ih => 
    rw [sum_range_succ,ih,depthMean]
    push_cast
    field_simp
    <;> ring

theorem depthSq_sum (n : ℕ) : (∑ j∈range n, depthSq j) =
    ((n:ℝ)+1)*depthSq n - 2*((n:ℝ)+1)*depthMean n+n := by
  induction n with
  | zero => norm_num [depthMean,depthSq]
  | succ n ih => 
    rw [sum_range_succ,ih,depthSq,depthMean]
    push_cast
    field_simp
    <;> ring

def jointMean (a b : ℕ) := depthMean a + depthMean b
def jointSq (a b : ℕ) := depthSq a + depthSq b + 2*depthMean a*depthMean b

theorem jointSq_bound (a b : ℕ) : jointSq a b ≤ (jointMean a b+1)^2 := by
  have ha := depthSq_bound a
  have hb := depthSq_bound b
  have h1 := depthMean_nn a
  have h2 := depthMean_nn b
  unfold jointSq jointMean
  nlinarith only [ha,hb,h1,h2]

theorem jointMean_sum (a b : ℕ) :
    (∑ j∈range a, jointMean j b)+(∑ j∈range b, jointMean a j) =
      ((a:ℝ)+b+1)*jointMean a b-((a:ℝ)+b) := by
  unfold jointMean
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [depthMean_sum,depthMean_sum]
  ring

theorem jointSq_sum (a b : ℕ) :
    (∑ j∈range a, jointSq j b)+(∑ j∈range b, jointSq a j) =
      ((a:ℝ)+b+1)*jointSq a b-2*((a:ℝ)+b+1)*jointMean a b+((a:ℝ)+b)+2*depthMean a*depthMean b := by
  unfold jointSq jointMean
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←sum_mul,←mul_sum]
  rw [depthSq_sum,depthSq_sum,depthMean_sum,depthMean_sum]
  ring

theorem depthMean_linear (n : ℕ) : depthMean n≤(n:ℝ)/2 := by
  induction n with
  | zero => norm_num [depthMean]
  | succ n ih =>
    rw [depthMean,Nat.cast_succ]
    have h : 1/((n:ℝ)+2)≤1/2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith only [h,ih]

theorem depthMean_square (n : ℕ) : depthMean n^2≤n := by
  induction n with
  | zero => norm_num [depthMean]
  | succ n ih =>
    rw [depthMean,Nat.cast_succ]
    have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
    have hm : depthMean n≤(n:ℝ)/2 := depthMean_linear n
    have hp : 0 ≤ 1/((n:ℝ)+2) := by positivity
    have hq : 1/((n:ℝ)+2)≤1 := by apply div_le_one_of_le₀ <;> linarith
    have h2 : 2*depthMean n*(1/((n:ℝ)+2))≤(n:ℝ)*(1/((n:ℝ)+2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hp
    have h3 : (1/((n:ℝ)+2))^2≤1/((n:ℝ)+2) := by nlinarith only [mul_le_mul_of_nonneg_left hq hp]
    have h4 : ((n:ℝ)+1)*(1/((n:ℝ)+2))≤1 := by
      rw [mul_one_div,div_le_one (by positivity)]; linarith
    nlinarith only [ih,h2,h3,h4]

theorem depthMean_cross (a b : ℕ) : 2*depthMean a*depthMean b ≤ (a:ℝ)+b := by
  nlinarith only [depthMean_square a,depthMean_square b,sq_nonneg (depthMean a-depthMean b)]

def jointSqPrice (a b : ℕ) := jointSq a b + jointMean a b + 1/2
theorem jointSqPrice_bound (a b : ℕ) : jointSqPrice a b≤(jointMean a b+1)^2 := by
  unfold jointSqPrice jointSq jointMean
  nlinarith only [depthSq_bound a,depthSq_bound b]

def depthPrice (c B : ℝ) (r a b : ℕ) :=
  B*((r:ℝ)^2+3*r+2+(2*r+3)*jointMean a b+jointSqPrice a b+c*(r+1+jointMean a b))

theorem depthPrice_step (c B : ℝ) (hB : 0≤B) (r a b : ℕ) :
    B*((r:ℝ)+1)*(r+2+c) +
      (∑ j∈range a, depthPrice c B (r+1) (a-1-j) b) +
      (∑ j∈range b, depthPrice c B (r+1) a j) ≤ (a+b+1:ℕ)*depthPrice c B r a b := by
  rw [show (∑ j∈range a, depthPrice c B (r+1) (a-1-j) b) =
      ∑ j∈range a, depthPrice c B (r+1) j b by
    rw [sum_range_reflect (f:=fun j=>depthPrice c B (r+1) j b)]]
  have hm := jointMean_sum a b
  have hs := jointSq_sum a b
  have hc := mul_le_mul_of_nonneg_left (depthMean_cross a b) hB
  have hB2 := mul_nonneg hB (show (0:ℝ)≤1/2 by norm_num)
  unfold depthPrice jointSqPrice
  push_cast
  simp only [mul_add,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
  have h0 : B * ((a:ℝ)+b+1) * (jointMean a b) =
      B * ((∑ j∈range a, jointMean j b)+(∑ j∈range b, jointMean a j)+((a:ℝ)+b)) := by rw [hm]; ring
  have h1 : B*((r:ℝ)+1)*((r:ℝ)+2+c) ≤ B*((r:ℝ)+1)*((r:ℝ)+2+c) := le_rfl
  -- normalize all coefficients of joint first and second sums.
  nlinarith only [hc,hB2,congrArg (fun x:ℝ=>B*x) hs,
      congrArg (fun x:ℝ=>B*x) hm,
      congrArg (fun x:ℝ=>B*r*x) hm,
      congrArg (fun x:ℝ=>B*c*x) hm]

#print axioms jointSq_sum
#print axioms depthPrice_step
end EHReflect.Moments.Coupled
