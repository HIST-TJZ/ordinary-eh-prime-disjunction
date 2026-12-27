import EHReflect.K497K1GridPartition
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius

def rectWeight (N i j : ℕ) : ℝ := if j=i+1 then 2/(N:ℝ) else
  (1/(N:ℝ))^2/4*(1/(cell N j-cell N i)+1/(cell N j-cell N (i+1))+
    1/(cell N (j+1)-cell N i)+1/(cell N (j+1)-cell N (i+1)))

def gapCap (lo hi : ℕ→ℝ) (i j : ℕ) : ℝ := max (|lo i-hi j|) (|hi i-lo j|)

theorem gapCap_nn (lo hi : ℕ→ℝ) (i j : ℕ) : 0≤gapCap lo hi i j := (abs_nonneg _).trans (le_max_left _ _)
theorem gapCap_bound {lo hi : ℕ→ℝ} {i j : ℕ} {u v : ℝ}
    (h₁ : lo i≤u) (h₂ : u≤hi i) (h₃ : lo j≤v) (h₄ : v≤hi j) : |u-v|≤gapCap lo hi i j := by
  apply abs_le.mpr
  unfold gapCap
  have ha := (le_abs_self (lo i-hi j)).trans (le_max_left _ _ : |lo i-hi j|≤max |lo i-hi j| |hi i-lo j|)
  have hb := (neg_le_abs (lo i-hi j)).trans (le_max_left _ _ : |lo i-hi j|≤max |lo i-hi j| |hi i-lo j|)
  have hc := (le_abs_self (hi i-lo j)).trans (le_max_right _ _ : |hi i-lo j|≤max |lo i-hi j| |hi i-lo j|)
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hb,hc]

theorem cell_width (N i : ℕ) : cell N (i+1)-cell N i=1/(N:ℝ) := by unfold cell;push_cast;ring

theorem cell_strict {N : ℕ} (hN : 0<N) : StrictMono (cell N) := by
  intro i j hij
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)

theorem rectCost_bound {g : ℝ→ℝ} (hg : Continuous g) (hc : Continuous (Function.uncurry (pairKernel g)))
    {N i j : ℕ} (hN : 0<N) (hi : i+1≤j) (lo hi' : ℕ→ℝ)
    (hI : ∀ x∈Icc (cell N i) (cell N (i+1)),lo i≤g x ∧ g x≤hi' i)
    (hJ : ∀ x∈Icc (cell N j) (cell N (j+1)),lo j≤g x ∧ g x≤hi' j) :
    rectCost g N i j≤gapCap lo hi' i j^2*rectWeight N i j := by
  have hgap : ∀ x∈Icc (cell N i) (cell N (i+1)),∀ y∈Icc (cell N j) (cell N (j+1)),|g x-g y|≤gapCap lo hi' i j :=
    fun x hx y hy=>gapCap_bound (hI x hx).1 (hI x hx).2 (hJ y hy).1 (hJ y hy).2
  have h₁ := cell_strict hN (Nat.lt_succ_self i)
  have h₂ := cell_strict hN (Nat.lt_succ_self j)
  have hint := outer_rect_integrable hc h₁.le h₂.le
  by_cases hj : j=i+1
  · subst j
    unfold rectCost pairKernel at *
    rw [rectWeight,if_pos rfl]
    have h := adjacent_rect hg h₁ h₂ (gapCap_nn lo hi' i (i+1)) hgap hint
    rw [cell_width,cell_width] at h
    exact h.trans_eq (by ring)
  · have hh := cell_strict hN (show i+1<j by omega)
    unfold rectCost pairKernel at *
    rw [rectWeight,if_neg hj]
    have h := separated_rect hg h₁ hh h₂ (gapCap_nn lo hi' i j) hgap hint
    rw [cell_width,cell_width] at h
    exact h.trans_eq (by ring)

theorem grid_bound {g : ℝ→ℝ} (hg : Continuous g) {B : ℝ} (hB : 0≤B)
    (hLip : ∀ x y,|g x-g y|≤B*|x-y|) {N : ℕ} (hN : 0<N) (lo hi' : ℕ→ℝ)
    (hbox : ∀ i<N,∀ x∈Icc (cell N i) (cell N (i+1)),lo i≤g x ∧ g x≤hi' i) :
    (∫ x in (0:ℝ)..1,∫ y in x..1,pairKernel g x y)≤
      ∑ i∈range N,(B^2*(1/(N:ℝ))^3/6+∑ k∈range (N-(i+1)),gapCap lo hi' i (i+1+k)^2*rectWeight N i (i+1+k)) := by
  have hc := pairKernel_cont hg hB hLip
  rw [triangle_grid hc hN]
  apply sum_le_sum
  intro i hi
  have hdiag := inner_diag_bound hB hLip hc (cell_mono N (Nat.le_succ i))
  rw [cell_width] at hdiag
  apply add_le_add hdiag
  apply sum_le_sum
  intro k hk
  have hj : i+1+k<N := by have := mem_range.mp hk;omega
  exact rectCost_bound hg hc hN (by omega) lo hi' (hbox i (mem_range.mp hi)) (hbox _ hj)

#print axioms grid_bound
end EHReflect.Resolution.K497
