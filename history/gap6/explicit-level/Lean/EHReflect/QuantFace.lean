import EHReflect.QuantObstruction

/-! Removing thin faces from a three-part simplex with a bounded density. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology MeasureTheory Limit Moments Set

variable {t B : ℝ}

theorem chosen_thin (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ l, chosen (below t) 0 l ∂simplex 2 1) ≤ t := by
  have hf := (below_test t).at_coord (1+2) 0
  have hi := hf.split_int (s:=1) zero_le_one le_rfl
  let f := residual 1 1 (chosen (below t) 0)
  have h₁ : IntervalIntegrable f volume 0 t :=
    hi.mono_set (by rw [uIcc_of_le ht.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl ht')
  have h₂ : IntervalIntegrable f volume t 1 :=
    hi.mono_set (by rw [uIcc_of_le ht',uIcc_of_le zero_le_one]; exact Icc_subset_Icc ht.le le_rfl)
  have h₃ : (∫ x in t..1, f x) = 0 := by
    rw [intervalIntegral.integral_of_le ht']
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp [f,residual,chosen,below,not_le.mpr hx.1]
  rw [hf.split zero_le_one le_rfl,← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    h₃,add_zero]
  have hu : |∫ x in (0:ℝ)..t, f x| ≤ 1*(t-0) := by
    apply interval_bound ht.le
    intro x hx
    rw [← Real.norm_eq_abs]
    apply STest.int_bound (n:=1) zero_le_one _ (show 1-x ≤ 1 by linarith [hx.1])
    intro l hl hb
    simp only [chosen,List.getD_cons_zero,below]
    split <;> simp
  exact (le_abs_self _).trans (by simpa using hu)

theorem words_thin (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ l, wordSum (below t) l ∂simplex 2 1) ≤ 3*t := by
  have h := sum_chosen (n:=2) (f:=fun _ => (1:ℝ)) (fun _ _ _ => rfl) (below_test t)
    (STest.const 3 1) zero_le_one (le_refl 1)
  norm_num at h
  rw [h]
  exact mul_le_mul_of_nonneg_left (chosen_thin ht ht') (by norm_num)

theorem pay_face {l : Parts} (hl : l.length = 3) (hp : posList l) (ht : 0 < t)
    {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ B) :
    x ≤ B * wordSum (below t) l + (t^3)⁻¹ * (l.prod*x) := by
  by_cases hs : l ∈ small t
  · exact (hb.trans (le_mul_of_one_le_right (hx.trans hb) ((wordSum_below t l).2 hs))).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (pos_product hp).le hx)))
  have he : ∀ y ∈ l, t ≤ y := fun y hy => le_of_not_ge fun hh => hs ⟨y,hy,hh⟩
  have hp' : t^l.length ≤ l.prod := by
    clear hl hs hp
    induction l with
    | nil => simp
    | cons y l ih =>
      obtain ⟨h₀,h₁⟩ := List.forall_mem_cons.mp he
      rw [List.length_cons,pow_succ',List.prod_cons]
      exact mul_le_mul h₀ (ih h₁) (by positivity) (ht.le.trans h₀)
  rw [hl] at hp'
  apply le_add_of_nonneg_of_le (mul_nonneg (hx.trans hb) (wordSum_below t l).1)
  rw [le_inv_mul_iff₀ (by positivity : 0 < t^3)]
  exact mul_le_mul_of_nonneg_right hp' hx

theorem third_unweight {f : Parts → ℝ} (hf : AllTests f) (hp : Almost (fun l => 0 ≤ f l))
    (hu : ∀ᵐ l ∂simplex 2 1, f l ≤ B) (hB : 0 ≤ B) (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ l, f l ∂simplex 2 1) ≤ B*(3*t) + (t^3)⁻¹ * productMass f 2 := by
  have hi := (((below_test t).sum (2+1)).integrable (s:=1) le_rfl).const_mul B
  have hj := (product_integrable hf 2).const_mul ((t^3)⁻¹)
  have hm : f ≤ᵐ[simplex 2 1] fun l =>
      B * wordSum (below t) l + (t^3)⁻¹ * (l.prod*f l) := by
    filter_upwards [simplex_ae 2 1,hu,hp 2] with l hl hb hx
    exact pay_face hl.1 hl.2.1 ht hx hb
  refine (integral_mono_ae ((hf (2+1)).integrable le_rfl) (hi.add hj) hm).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul,integral_const_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (words_thin ht ht') hB) _

#print axioms third_unweight
end EHReflect.Resolution
