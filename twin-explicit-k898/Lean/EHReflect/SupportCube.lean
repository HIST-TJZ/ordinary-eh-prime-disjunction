import EHReflect.SupportAtom

/-! Use a product density on the independent variables. Only one eliminated coordinate has no cutoff saving. -/
noncomputable section
namespace EHReflect.Resolution.Support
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
    exact mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ) ≤ 18)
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

end EHReflect.Resolution.Support
