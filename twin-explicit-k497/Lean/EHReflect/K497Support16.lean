import EHReflect.ABudgetHeteroCaps
import EHReflect.SupportMass

/-! In the fourth moment, a coordinate beyond the support does not double the difference. Assign it weight one. -/
noncomputable section
namespace EHReflect.Resolution.Support16
open Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

def coeff (f x : ℝ) := if f < x then (1:ℝ) else 16
def atom (u f x : ℝ) := densityAtom u x * coeff f x
def measureProd (u f : ℝ) (t : Parts) := (t.map (atom u f)).prod
def price (u f : ℝ) := 16*Real.log (1/u) - 15*Real.log (1/f)

variable {u f s x : ℝ}

theorem atom_pos (hu : 0 < u) (f x : ℝ) : 0 ≤ atom u f x := by
  have ht : 0 ≤ densityAtom u x := by simpa [density] using density_nonneg hu [x]
  exact mul_nonneg ht (by unfold coeff; split <;> norm_num)

theorem atom_top (hu : 0 < u) (f x : ℝ) : atom u f x ≤ 16*(1/u) := by
  have ht : densityAtom u x ≤ 1/u := by simpa [density] using density_bound hu [x]
  rw [mul_comm,atom]
  exact mul_le_mul ht (by unfold coeff; split <;> norm_num)
    (by unfold coeff; split <;> norm_num) (by positivity)

theorem atom_eq (h : u ≤ f) :
    atom u f = fun x => 16*densityAtom u x - 15*densityAtom f x := by
  funext x
  by_cases hh : f < x
  · simp only [atom,coeff,densityAtom,sieveGate,if_pos hh,if_pos (h.trans_lt hh)]
    ring
  simp only [atom,coeff,densityAtom,sieveGate,if_neg hh]
  ring

theorem atom_int (hu : 0 < u) (h : u ≤ f) (ht : f ≤ 1) :
    (∫ x, atom u f x ∂unitMeasure) = price u f := by
  have hf := hu.trans_le h
  rw [atom_eq h,integral_sub ((densityAtom_test hu).integrable.const_mul _)
    ((densityAtom_test hf).integrable.const_mul _),integral_const_mul,integral_const_mul,
    densityAtom_int hu (h.trans ht),densityAtom_int hf ht,price]

theorem price_nn (hu : 0 < u) (h : u ≤ f) (ht : f ≤ 1) : 0 ≤ price u f := by
  rw [← atom_int hu h ht]
  exact integral_nonneg (atom_pos hu f)

theorem prod_cons (u f x : ℝ) (t : Parts) :
    measureProd u f (x::t) = atom u f x * measureProd u f t := by simp [measureProd]

theorem prod_pos (hu : 0 < u) (f : ℝ) (t : Parts) :
    0 ≤ measureProd u f t := by
  induction t with
  | nil => simp [measureProd]
  | cons x t ih =>
    rw [prod_cons]
    exact mul_nonneg (atom_pos hu f x) ih

theorem prod_test (hu : 0 < u) (h : u ≤ f) (k : ℕ) : STest k (measureProd u f) := by
  refine ⟨?_,(16*(1/u))^k,by positivity,?_⟩
  · have ha : Measurable (atom u f) := by
      rw [atom_eq h]
      exact (measurable_const.mul (densityAtom_test hu).meas).sub
        (measurable_const.mul (densityAtom_test (hu.trans_le h)).meas)
    apply parts_by_chart
    intro a hb
    induction a with
    | nil => simp [measureProd]
    | cons x a ih =>
      rw [List.forall_mem_cons] at hb
      simp only [List.map_cons,prod_cons]
      exact (ha.comp hb.1).mul (ih hb.2)
  · intro t hl hb
    rw [abs_of_nonneg (prod_pos hu f t),← hl]
    clear hl hb
    induction t with
    | nil => simp [measureProd]
    | cons x t ih =>
      rw [prod_cons,List.length_cons,pow_succ']
      exact mul_le_mul (atom_top hu f x) ih (prod_pos hu f _) (by positivity)

theorem prod_int (hu : 0 < u) (h : u ≤ f) (ht : f ≤ 1) (n : ℕ) :
    (∫ l, measureProd u f l ∂cube n) = price u f ^ n := by
  induction n with
  | zero => simp [cube,measureProd]
  | succ n ih =>
    rw [(prod_test hu h (n+1)).cube_split]
    simp_rw [prod_cons,integral_const_mul,ih]
    rw [integral_mul_const,atom_int hu h ht,pow_succ']

#print axioms atom_int
#print axioms prod_int

end EHReflect.Resolution.Support16



/-! Use a product density on the independent variables. Only one eliminated coordinate has no cutoff saving. -/
noncomputable section
namespace EHReflect.Resolution.Support16
open Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

variable {u f s x B : ℝ} {F : ℝ → ℝ} {l : Parts}

theorem four_diff {a b d c : ℝ} (hd : 0 ≤ d) (ha : d*a^4 ≤ c) (hb : d*b^4 ≤ c) :
    d*(a-b)^4 ≤ 16*c := by
  have h : |a-b| ≤ 2*max |a| |b| := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hp := pow_le_pow_left₀ (abs_nonneg _) h 4
  rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,← pow_mul,mul_pow] at hp
  norm_num only [Nat.reduceMul, Nat.reducePow] at hp
  refine (mul_le_mul_of_nonneg_left hp hd).trans ?_
  rcases le_total |a| |b| with ht|ht
  · rw [max_eq_right ht,← abs_pow,abs_of_nonneg (by positivity : 0 ≤ b^4)]
    linarith only [hb]
  rw [max_eq_left ht,← abs_pow,abs_of_nonneg (by positivity : 0 ≤ a^4)]
  linarith only [ha]

theorem unmarked (hu : 0 < u) (hb : ∀ t, 0 ≤ t → |F t| ≤ B)
    (he : ∀ t, f ≤ t → F t = 0) (hl : posList l) (hx : 0 ≤ x) :
    density u l * (diff l F x)^4 ≤ measureProd u f l * B^4 := by
  induction l generalizing x with
  | nil =>
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hb _ hx) 4
    rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ F x^4)] at hp
    simpa [density,measureProd] using hp
  | cons y t ih =>
    obtain ⟨hy,ht⟩ := List.forall_mem_cons.mp hl
    have ht' : 0 ≤ densityAtom u y := by simpa [density] using density_nonneg hu [y]
    rw [diff_cons,density_cons,prod_cons,atom,mul_assoc,mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht'
    by_cases h : f < y
    · rw [coeff,if_pos h,one_mul,diff_tail he ht (h.le.trans (le_add_of_nonneg_left hx)),sub_zero]
      exact ih ht hx
    rw [coeff,if_neg h]
    refine (four_diff (density_nonneg hu t) (ih ht hx)
      (ih ht (add_nonneg hx hy.le))).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ) ≤ 16)
      (mul_nonneg (prod_pos hu f t) (by positivity))

theorem cell (hu : 0 < u) (hb : ∀ t, 0 ≤ t → |F t| ≤ B)
    (he : ∀ t, f ≤ t → F t = 0) (s : ℝ) (hl : posList l) :
    cubeCell u s (testFour F) l ≤ 16*B^4*measureProd u f l := by
  rw [cubeCell,sieveGate]
  split
  · rename_i h
    rw [testFour,finish,Q_perm (List.perm_append_singleton _ _) F,Q,diff_cons,zero_add]
    exact (four_diff (density_nonneg hu l) (unmarked hu hb he hl le_rfl)
      (unmarked hu hb he hl (hu.trans h).le)).trans_eq (by ring)
  exact mul_nonneg (by positivity) (prod_pos hu f l)

theorem rank (hu : 0 < u) (h : u ≤ f) (ht : f ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : ProfileTest F)
    (hb : ∀ t, 0 ≤ t → |F t| ≤ B) (he : ∀ t, f ≤ t → F t = 0) (n : ℕ) :
    s*natInt n u s (testFour F) ≤ 16*B^4*(price u f)^n / n.factorial := by
  rw [natInt_cube hu hs hs' (ha.four _) (Q_pow_symm F 4),← prod_int hu h ht n,
    ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono_ae (cubeCell_integrable hu hs' (ha.four _))
    ((prod_test hu h n).cube_integrable.const_mul _)
  filter_upwards [cube_ae n] with t ht
  exact cell hu hb he s ht.2

#print axioms four_diff
#print axioms unmarked
#print axioms rank

end EHReflect.Resolution.Support16



/-! Use the rescaled cutoff u, so that the original cutoff is f*u. The only large-coordinate cost is 1/f. -/
noncomputable section
namespace EHReflect.Resolution.Support16
open Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

variable {u f s B : ℝ} {F : ℝ → ℝ} {n : ℕ}
theorem exp_price (hu : 0 < u) (hf : 0 < f) :
    Real.exp (price (f*u) f) = (1/f)*(1/u)^16 := by
  rw [price,show 1/(f*u) = 1/f*(1/u) by ring,
    Real.log_mul (by positivity : 1/f ≠ 0) (by positivity : 1/u ≠ 0)]
  rw [show 16*(Real.log (1/f)+Real.log (1/u))-15*Real.log (1/f) =
       Real.log (1/f) + (16:ℕ)*Real.log (1/u) by push_cast;ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity : 0 < 1/f),
    Real.exp_log (by positivity : 0 < 1/u)]

theorem rough (hu : 0 < u) (hu' : u ≤ 1) (hf : 0 < f) (ht : f ≤ 1)
    (hs : 1/8 ≤ s) (hs' : s ≤ 1) (h : SmoothCost n B F) (he : Ends F) (m : ℕ) :
    Support.cost m u f s F ≤ 144*B^4*(1/f)*(1/u)^16 := by
  have hs₀ : 0 < s := by linarith
  have hh := mul_pos hf hu
  have hv := mul_le_of_le_one_right hf.le hu'
  have hp := price_nn hh hv ht
  have ha : s * Support.cost m u f s F ≤ 16*B^4*Real.exp (price (f*u) f) := by
    rw [Support.cost,rankTotal,mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hp m)
      (show 0 ≤ 16*B^4 by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [one_mul,← mul_div_assoc]
    exact Support16.rank hh hv ht hs₀.le hs' (scaled hf h.profile)
      (fun _ hx => h.bound _ (div_nonneg hx hf.le))
      (fun _ hx => he _ ((one_le_div hf).mpr hx)) i
  rw [exp_price hu hf] at ha
  apply le_of_mul_le_mul_left _ hs₀
  have hx := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ 144*B^4*(1/f)*(1/u)^16 by positivity)
  have hy : 0 ≤ B^4*(1/f)*(1/u)^16 := by positivity
  linarith only [ha,hx,hy]


#print axioms rough
end EHReflect.Resolution.Support16
