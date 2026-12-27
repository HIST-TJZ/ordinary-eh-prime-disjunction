import EHReflect.Radius47Discrete

/-! A finite, purely algebraic correction-energy estimate. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Moments Grid

theorem mixedEnergy_nn (D : ℕ) (F : ℕ → ℝ) : 0 ≤ mixedEnergy D F := by
  unfold mixedEnergy
  positivity

theorem mixedEnergy_lip {D : ℕ} (hd : 0 < D) {F : ℕ → ℝ} (B : ℝ)
    (hb : 0 ≤ B) (h : ∀ i j, j+i<D →
      |(D:ℝ)*step (step F i) 1 j| ≤ B*(i/D)) :
    mixedEnergy D F ≤ B^2 := by
  unfold mixedEnergy
  have hh (i : ℕ) (hi : i ∈ range D) :
      (1/(i:ℝ)^2) * (∑ j ∈ range (D-i), ((D:ℝ)*step (step F i) 1 j)^2) ≤
        B^2/D := by
    by_cases hz : i=0
    · rw [hz]
      simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),div_zero,zero_mul]
      positivity
    have hsq (j : ℕ) (hj : j ∈ range (D-i)) :
        ((D:ℝ)*step (step F i) 1 j)^2 ≤ (B*(i/D))^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i j (by rw [mem_range] at hj; omega)) 2
    have ht := sum_le_sum hsq
    rw [sum_const,card_range,nsmul_eq_mul] at ht
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    calc
      _ ≤ (1/(i:ℝ)^2) * ((D:ℝ)*(B*(i/D))^2) := by
        gcongr
        exact_mod_cast Nat.sub_le D i
      _ = B^2/D := by
        have hd' : (D:ℝ) ≠ 0 := by positivity
        have hi' : (i:ℝ) ≠ 0 := by exact_mod_cast hz
        field_simp
        ring
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem mixedEnergy_add {D : ℕ} (F G : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    mixedEnergy D (fun j => F j + G j) ≤
      (1+t)*mixedEnergy D F + (1+1/t)*mixedEnergy D G := by
  unfold mixedEnergy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm (1+t),mul_left_comm (1+1/t),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  let x := (D:ℝ)*step (step F i) 1 j
  let y := (D:ℝ)*step (step G i) 1 j
  have he : (D:ℝ)*step (step (fun j => F j+G j) i) 1 j = x+y := by
    unfold x y step
    ring
  rw [he]
  apply le_of_mul_le_mul_left _ ht
  calc
    _ ≤ t*((1+t)*x^2+(1+1/t)*y^2) := by
      have hx := sq_nonneg (t*x-y)
      field_simp [ht.ne']
      nlinarith only [hx]

theorem project_step {D i j : ℕ} (h : j+i<D) (F : ℕ → ℝ) :
    (D:ℝ)*step (step (reflectAverage D F) i) 1 j =
      ((D:ℝ)*step (step F i) 1 j +
        (D:ℝ)*step (step F i) 1 (D-i-1-j))/2 := by
  simp only [step,reflectAverage]
  have h1 : D-(j+i) = D-i-1-j+1 := by omega
  have h2 : D-j = D-i-1-j+1+i := by omega
  have h3 : D-(j+1) = D-i-1-j+i := by omega
  have h4 : D-(j+1+i) = D-i-1-j := by omega
  rw [h1,h2,h3,h4]
  ring

theorem projected_bend {D : ℕ} {F : ℕ → ℝ} {B : ℝ}
    (h : ∀ i j, j+i<D → |(D:ℝ)*step (step F i) 1 j| ≤ B*(i/D)) :
    ∀ i j, j+i<D → |(D:ℝ)*step (step (reflectAverage D F) i) 1 j| ≤ B*(i/D) := by
  intro i j hj
  rw [project_step hj,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans ?_
  have h' := add_le_add (h i j hj) (h i (D-i-1-j) (by omega))
  linarith only [h']

#print axioms project_step
#print axioms projected_bend
theorem project_add (D : ℕ) (F G : ℕ → ℝ) :
    reflectAverage D (fun j => F j+G j) =
      fun j => reflectAverage D F j + reflectAverage D G j := by
  funext j
  unfold reflectAverage
  ring

theorem mixed_local {D : ℕ} {F G : ℕ → ℝ} (h : ∀ i ≤ D, F i=G i) :
    mixedEnergy D F = mixedEnergy D G := by
  unfold mixedEnergy
  apply sum_congr rfl
  intro i hi
  congr 1
  apply sum_congr rfl
  intro j hj
  have h' := mem_range.mp hi
  have h'' := mem_range.mp hj
  simp only [step]
  rw [h j (by omega),h (j+i) (by omega),h (j+1) (by omega),h (j+1+i) (by omega)]

theorem mixed_affine (D : ℕ) (F : ℕ → ℝ) (a b : ℝ) :
    mixedEnergy D (fun j => F j + (a*j+b)) = mixedEnergy D F := by
  unfold mixedEnergy
  apply sum_congr rfl
  intro i hi
  congr 1
  apply sum_congr rfl
  intro j hj
  congr 2
  simp only [step,Nat.cast_add,Nat.cast_one]
  ring

#print axioms project_add
#print axioms mixed_local
#print axioms mixed_affine
theorem reflect_sum (N : ℕ) (H : ℕ → ℝ) :
    (∑ j ∈ range N,H (N-1-j)) = ∑ j ∈ range N,H j := by
  refine sum_bij' (fun j _ => N-1-j) (fun j _ => N-1-j) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    apply mem_range.mpr
    change N-1-j<N
    have := mem_range.mp hj
    omega
  · intro j hj
    apply mem_range.mpr
    change N-1-j<N
    have := mem_range.mp hj
    omega
  · intro j hj
    change N-1-(N-1-j)=j
    have := mem_range.mp hj
    omega
  · intro j hj
    change N-1-(N-1-j)=j
    have := mem_range.mp hj
    omega
  · intro j hj
    rfl

theorem projected_energy (D : ℕ) (F : ℕ → ℝ) :
    mixedEnergy D (reflectAverage D F) ≤ mixedEnergy D F := by
  unfold mixedEnergy
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let H := fun j : ℕ => (D:ℝ)*step (step F i) 1 j
  have hs : (∑ j ∈ range (D-i), ((D:ℝ)*step (step (reflectAverage D F) i) 1 j)^2) ≤
      ∑ j ∈ range (D-i), ((H j)^2+(H (D-i-1-j))^2)/2 := by
    apply sum_le_sum
    intro j hj
    rw [project_step (by have := mem_range.mp hj; omega)]
    change ((H j+H (D-i-1-j))/2)^2 ≤ _
    nlinarith only [sq_nonneg (H j-H (D-i-1-j))]
  refine hs.trans_eq ?_
  rw [← sum_div,sum_add_distrib,reflect_sum (D-i) (fun j => H j^2)]
  change ((∑ j ∈ range (D-i), H j^2)+(∑ j ∈ range (D-i), H j^2))/2 = _
  ring

#print axioms projected_energy
#print axioms mixedEnergy_lip
#print axioms mixedEnergy_add
end EHReflect.Resolution.Radius
