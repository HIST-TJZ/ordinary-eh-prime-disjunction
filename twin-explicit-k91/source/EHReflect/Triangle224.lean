import EHReflect.TensorEventual224

noncomputable section
namespace EHReflect.Resolution.Triangle224
open Set MeasureTheory Filter Topology Short Finset Arithmetic
open scoped ContDiff
open Cell224 (cell cell_smooth cell_cost cell_ends cell_bounds cell_zero cell_one cell_energy grid_ortho)
open CrossLane224 (kernel)
open MaskCross224 (maskF)

def I := range 1000
def C (i j : ℕ) : ℝ := if i+j<1000 then 1/500500 else 0
def h (r : ℝ) := r/1024
def F (r : ℝ) (i : ℕ) := cell (i*h r) (h r)

theorem count_row {i : ℕ} (hi : i∈I) :
    (∑ j∈I,if i+j<1000 then (1:ℕ) else 0)=1000-i := by
  rw [← sum_filter]
  have he : I.filter (fun j=>i+j<1000)=range (1000-i) := by
    ext j
    simp only [I,mem_filter,Finset.mem_range]
    omega
  rw [he]
  simp

theorem coeff_sum : (∑ i∈I,∑ j∈I,C i j)=1 := by
  have hrow (i) (hi : i∈I) : (∑ j∈I,C i j)=(1000-i:ℕ)*(1/500500:ℝ) := by
    unfold C
    have h := count_row hi
    rw [← h,Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro j _
    split <;> simp
  rw [sum_congr rfl hrow, ← sum_mul,← Nat.cast_sum]
  have he : (∑ i∈I,(1000-i))=500500 := by
    unfold I
    rw [← sum_range_reflect (fun i => 1000-i) 1000]
    have hsum : (∑ i∈range 1000,(1000-(1000-1-i)))=(∑ i∈range 1000,(i+1)) := by
      apply sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      omega
    rw [hsum,sum_add_distrib,sum_range_id]
    norm_num
  rw [he]
  norm_num

theorem coeff_sq_sum : (∑ i∈I,∑ j∈I,(C i j)^2)=1/500500 := by
  have he (i j) : (C i j)^2=(1/500500:ℝ)*C i j := by unfold C; split <;> norm_num
  simp_rw [he,← mul_sum]
  rw [coeff_sum,mul_one]

theorem h_pos {r : ℝ} (hr : 0<r) : 0<h r := by unfold h; positivity

theorem width_cap {r : ℝ} (hr : 0<r) (hr' : r≤501/1000) {i : ℕ} (hi : i∈I) :
    (i:ℝ)*h r+h r≤49/100 := by
  have hi' : (i:ℝ)+1≤1000 := by exact_mod_cast Finset.mem_range.mp hi
  have he := mul_le_mul_of_nonneg_right hi' (h_pos hr).le
  unfold h at *
  nlinarith only [he,hr']

theorem cell_unit {r : ℝ} (hr : 0<r) (i : ℕ) : F r i 0=1 :=
  cell_one (h_pos hr) (mul_nonneg (Nat.cast_nonneg _) (h_pos hr).le)

theorem support_pair {r : ℝ} (hr : 0<r) {i j : ℕ} (hc : C i j≠0) :
    (i:ℝ)*h r+h r+((j:ℝ)*h r+h r)≤r := by
  have hij : i+j<1000 := by
    by_contra hh
    exact hc (by simp [C,hh])
  have hcast : (i:ℝ)+(j:ℝ)+2≤1024 := by exact_mod_cast (show i+j+2≤1024 by omega)
  have hh := mul_le_mul_of_nonneg_right hcast (h_pos hr).le
  unfold h at *
  linarith only [hh]

theorem scalar_budget {r : ℝ} (hr : 0<r) :
    (1/500500:ℝ)*((1001/1000)/h r)^2≤(21/10)/r^2 := by
  calc
    _ = ((1/500500:ℝ)*(1001/1000*1024)^2)/r^2 := by
      unfold h
      field_simp [hr.ne']
      <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg r)

theorem joint_triangle {r : ℝ} (hr : 0<r) (hr' : r≤501/1000) :
    ∀ᶠ X : ℕ in atTop,∀ D⊆large X (pre X),
      (∑ i∈I×ˢI,∑ k∈I×ˢI,C i.1 i.2*C k.1 k.2*
        ((factor X*kernel (Real.log X) (large X (pre X)) (F r i.1) (F r k.1))*
         (factor X*EHReflect.Resolution.Thin.keep D*
           kernel (Real.log X) (large X (pre X))
             (maskF (Real.log X) (large X (pre X)) D (F r i.2))
             (maskF (Real.log X) (large X (pre X)) D (F r k.2)))))≤(21/10)/r^2 := by
  let η := 1/(10000*h r)
  have hη : 0<η := by unfold η; have := h_pos hr; positivity
  have hE (i) (hi : i∈I) : Ends (F r i) :=
    cell_ends (h_pos hr) ((width_cap hr hr' hi).trans (by norm_num))
  have hD (i) : ContDiff ℝ 1 (F r i) := (cell_smooth _ _).of_le (by simp)
  have hO : ∀ i∈I,∀ j∈I,i≠j → ∀ x∈Set.Icc (0:ℝ) 1,deriv (F r i) x*deriv (F r j) x=0 :=
    fun _ _ _ _ hne x _=>grid_ortho (h_pos hr) hne x
  classical
  -- Use finite-support choice: only coefficients of members matter.
  let B (i : ℕ) := if hi : i∈I then Classical.choose
    (cell_cost (h_pos hr) ((width_cap hr hr' hi).trans (by norm_num)) 6) else 0
  have hB (i) (hi : i∈I) : SmoothCost 6 (B i) (F r i) := by
    simp only [B,dif_pos hi]
    exact Classical.choose_spec (cell_cost (h_pos hr) ((width_cap hr hr' hi).trans (by norm_num)) 6)
  filter_upwards [TensorEventual224.joint_eventual I I (F r) (F r) B B hη hB hB hE hE
    (fun i _=>hD i) (fun i _=>hD i) hO hO] with X hX D hD'
  have hbound (i) (hi : i∈I) : energy497 (F r i)+η≤(1001/1000)/h r := by
    have he := cell_energy (h_pos hr) (mul_nonneg (Nat.cast_nonneg _) (h_pos hr).le)
      ((width_cap hr hr' hi).trans (by norm_num))
    unfold η
    apply le_trans (add_le_add_right he _)
    have hh := h_pos hr
    have ee : (8192/8191:ℝ)/h r+1/(10000*h r)=(8192/8191+1/10000)/h r := by field_simp [hh.ne']; ring
    rw [ee]
    exact div_le_div_of_nonneg_right (by norm_num) hh.le
  refine (hX D hD' C).trans ?_
  apply le_trans _ (scalar_budget hr)
  calc
    _ ≤ ∑ i∈I,∑ j∈I,(C i j)^2*((1001/1000:ℝ)/h r)^2 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rw [mul_assoc, sq ((1001/1000:ℝ)/h r)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hbound i hi) (hbound j hj)
        (add_nonneg (TensorEventual224.energy_nn _) hη.le) (by have := h_pos hr; positivity)) (sq_nonneg _)
    _ = _ := by simp_rw [← sum_mul]; rw [coeff_sq_sum]

#print axioms joint_triangle
end EHReflect.Resolution.Triangle224
