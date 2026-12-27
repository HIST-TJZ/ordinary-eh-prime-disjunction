import EHReflect.GridCover

/-! The cost of the projected polynomial is the entire discrete energy paid once, with no dyadic count or rank factor. -/
noncomputable section
namespace EHReflect.Resolution.Lattice
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate Coupling

variable {m z I G q L r a b j n d : ℕ} {F : ℝ → ℝ} {c : Parts → ℝ}
    {β : Type*} {v : Ultrafilter ℕ} {T : Tables β} {s : Bool}

def spend (L a n d : ℕ) (c : Parts → ℝ) (F : ℝ → ℝ) :=
  4/((n+1).factorial:ℝ)*(∫ t, c t * Grid.tested (Speed.length L a) (Grid.main d F) t ∂simplex n 1)

theorem Mesh.piece (h : Mesh m z I G q L r a b j)
    (hc : Core v T s m z G q a c)
    (hF : Continuous (Grid.main (2^b) F))
    (hn : n ∈ ranks r) :
    spend L a n (2^b) c F ≤
      4*(Four.dy q*((↑((2:ℕ)^b):ℝ)*Grid.mass (n+1) (2^b) (Grid.coeffs (2^b) 4 F))) := by
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  have hn' := mem_range.mp hn
  obtain ⟨C,hc'⟩ := hc.family
  have hpos : Almost (fun t => 0 ≤ c t) :=
    fun _ => .of_forall (fun t => (hc'.bounds t).1)
  have hu := h.size hn'
  have hm : ∀ w : Word, w.length = n+1 → 0 ∉ w →
      grade w ≤ Grid.cost n (Speed.length L a) (2^b) → integralMom c w ≤ Four.dy q := by
    intro w hw hp hg
    refine hc.even (by omega) hp (by rw [hw];exact he)
      ⟨le_rfl,Nat.cast_nonneg _,(Nat.cast_le.mpr hg).trans hu.hi⟩ ?_
    rw [hw]
    exact (Nat.succ_le_of_lt hn').trans h.bits
  have hx := Grid.rank_bound hc.basic hpos hm (le_refl _)
    (by have := h.order; omega : 0 < (2:ℕ)^b) (Four.dy_pos _).le hF (Grid.main_eq _ _)
  exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ 4/((n+1).factorial:ℝ) by positivity)).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)])

theorem under (r d : ℕ) (H : ℕ → ℝ) :
    (∑ n ∈ ranks r, Grid.mass (n+1) d H) ≤ Grid.total (r+1) d H := by
  rw [Grid.total,sum_range_succ']
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => Grid.mass_nn _ _ _)).trans (le_add_of_nonneg_right (Grid.mass_nn _ _ _))

theorem Mesh.sum_cost (h : Mesh m z I G q L r a b j)
    (hc : Core v T s m z G q a c) (hf : Grid.Slope F 8)
    (hF : Continuous (Grid.main (2^b) F)) :
    (∑ n ∈ ranks r, spend L a n (2^b) c F) ≤ Four.dy (L+32) := by
  let d := (2:ℕ)^b
  let H := Grid.coeffs d 4 F
  have hd : 0 < d := by unfold d;positivity
  have ht := (under r d H).trans (Grid.total_bound hd (r+1) H)
  have he := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d)).trans (Grid.coeffs_energy hd hf)
  refine (sum_le_sum (fun n hn => h.piece hc hF hn)).trans ?_
  rw [← mul_sum,← mul_sum,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (Four.dy_pos q).le)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  exact ((up2 4 2 (by norm_num) (by norm_num)).mul
    ((upDy q).mul (up2 16384 14 (by norm_num) (by norm_num)))).le
    (downDy (L+32)) (by have := h.fee; omega)

#print axioms Mesh.piece
#print axioms under
#print axioms Mesh.sum_cost
end EHReflect.Resolution.Lattice
