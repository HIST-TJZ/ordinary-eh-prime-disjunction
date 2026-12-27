import EHReflect.K91HybridEnergyRat
noncomputable section
namespace EHReflect.Resolution.K91
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
def expTail2 (x : ℚ) : ℚ := 2*expTerm x 201
def enegLo2 (x : ℚ) : ℚ := 1/(expSum x 200+expTail2 x)
theorem termFormula (x : ℚ) (n : ℕ) : expTerm x n=x^n/(n.factorial:ℚ) := by
  induction n with
  | zero => simp [expTerm]
  | succ n ih =>
    rw [expTerm,ih,pow_succ,Nat.factorial_succ]
    push_cast
    have h₁ : (n.factorial:ℚ)≠0 := by positivity
    have h₂ : (n:ℚ)+1≠0 := by positivity
    field_simp [h₁,h₂]; ring_nf; simp
theorem expSumFormula (x : ℚ) (n : ℕ) : expSum x n=∑ j∈range (n+1), x^j/(j.factorial:ℚ) := by
  induction n with
  | zero => simp [expSum]
  | succ n ih =>
    rw [expSum,ih,termFormula]
    exact (sum_range_succ (fun j=>x^j/(j.factorial:ℚ)) (n+1)).symm
theorem expTerm_real (x : ℚ) (n : ℕ) : (expTerm x n:ℝ)=(x:ℝ)^n/(n.factorial:ℝ) := by rw [termFormula];push_cast;ring
theorem expSum_real (x : ℚ) (n : ℕ) : (expSum x n:ℝ)=∑ j∈range (n+1), (x:ℝ)^j/(j.factorial:ℝ) := by rw [expSumFormula];push_cast;rfl
theorem exp_bounds2 {x : ℚ} (hx : 0≤x) (hx' : x≤101) :
    (expSum x 200:ℝ)≤Real.exp (x:ℝ) ∧ Real.exp (x:ℝ)≤((expSum x 200+expTail2 x:ℚ):ℝ) := by
  have hxr : 0≤(x:ℝ) := by exact_mod_cast hx
  have hxr' : (x:ℝ)≤101 := by exact_mod_cast hx'
  refine ⟨?_,?_⟩
  · rw [expSum_real]
    exact Real.sum_le_exp_of_nonneg hxr _
  · have h : ‖((x:ℝ):ℂ)‖ / (201:ℕ).succ≤1/2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hxr]
      norm_num
      linarith only [hxr']
    have he := Complex.exp_bound' (n:=201) h
    have heq : (((Real.exp (x:ℝ)-∑ j∈range 201,(x:ℝ)^j/(j.factorial:ℝ)):ℝ):ℂ)=
        Complex.exp ((x:ℝ):ℂ)-∑ j∈range 201,((x:ℝ):ℂ)^j/(j.factorial:ℂ) := by
      push_cast
      rfl
    rw [←heq,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hxr] at he
    have heR := he
    rw [Rat.cast_add,expSum_real,expTail2,Rat.cast_mul,expTerm_real]
    linarith only [(abs_le.mp heR).2]
theorem eneg_bounds2 {x : ℚ} (hx : 0≤x) (hx' : x≤101) :
    (enegLo2 x:ℝ)≤Real.exp (-(x:ℝ)) ∧ Real.exp (-(x:ℝ))≤(enegHi x:ℝ) := by
  have hxr : 0≤(x:ℝ) := by exact_mod_cast hx
  have hl : 0<(expSum x 200:ℝ) := by
    rw [expSum_real]
    have h := single_le_sum (f:=fun j : ℕ=>(x:ℝ)^j/(j.factorial:ℝ))
      (fun j hj=>by positivity) (show 0∈range 201 by decide)
    norm_num at h
    linarith
  obtain ⟨h1,h2⟩ := exp_bounds2 hx hx'
  rw [Real.exp_neg]
  unfold enegLo2 enegHi
  push_cast
  constructor
  · simpa only [one_div,Rat.cast_add] using (one_div_le_one_div_of_le (Real.exp_pos _) h2)
  · simpa only [one_div] using (one_div_le_one_div_of_le hl h1)
#print axioms exp_bounds2
#print axioms eneg_bounds2
end EHReflect.Resolution.K91
