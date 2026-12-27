import EHReflect.RadiusTile
import EHReflect.RadiusMesh

/-! The rank sum has coefficient eight times the marked energy. Its only moment requirement is grade at most twice the grid size. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate Coupling

variable {m z I G q L r a j n d : ℕ} {F : ℝ → ℝ} {c : Parts → ℝ}
    {β : Type*} {v : Ultrafilter ℕ} {T : Tables β} {s : Bool}

def spend (L a n d : ℕ) (c : Parts → ℝ) (F : ℝ → ℝ) :=
  4/((n+1).factorial:ℝ)*(∫ t, c t * (Grid.tested (Speed.length L a) (Grid.main d F) t * radius d t) ∂simplex n 1)

theorem Mesh.piece (h : Mesh m z I G q L r a j)
    (hc : Core v T s m z G q a c)
    (hF : Continuous (Grid.main (2^L) F))
    (hn : n ∈ ranks r) :
    spend L a n (2^L) c F ≤
      4*((Four.dy q*(2*(↑((2:ℕ)^L):ℝ)^2))*markedMass (n+1) (2^L) (Grid.coeffs (2^L) 4 F)) := by
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  have hn' := mem_range.mp hn
  obtain ⟨C,hc'⟩ := hc.family
  have hpos : Almost (fun t => 0 ≤ c t) :=
    fun _ => .of_forall (fun t => (hc'.bounds t).1)
  have hu := h.size
  have hm : ∀ w : Word, w.length = n+1 → 0 ∉ w →
      grade w ≤ 2*(2^L) → integralMom c w ≤ Four.dy q := by
    intro w hw hp hg
    refine hc.even (by omega) hp (by rw [hw];exact he)
      ⟨le_rfl,Nat.cast_nonneg _,(Nat.cast_le.mpr hg).trans hu.hi⟩ ?_
    rw [hw]
    exact (Nat.succ_le_of_lt hn').trans h.bits
  have hx := radius_rank (M:=Speed.length L a) hc.basic hpos hm
    (by have := h.order; omega : 0 < (2:ℕ)^L) (Four.dy_pos _).le hF (Grid.main_eq _ _)
  exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ 4/((n+1).factorial:ℝ) by positivity)).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)])

theorem under (r d : ℕ) (H : ℕ → ℝ) :
    (∑ n ∈ ranks r, markedMass (n+1) d H) ≤ markedTotal (r+1) d H := by
  rw [markedTotal,sum_range_succ']
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mark_nn _ _ _)).trans (le_add_of_nonneg_right (mark_nn _ _ _))

theorem Mesh.sum_cost (h : Mesh m z I G q L r a j)
    (hc : Core v T s m z G q a c) (hf : Grid.Slope F 8) (hb : Bend F 8192)
    (hF : Continuous (Grid.main (2^L) F)) :
    (∑ n ∈ ranks r, spend L a n (2^L) c F) ≤ Four.dy 41 := by
  let d := (2:ℕ)^L
  let H := Grid.coeffs d 4 F
  have hd : 2 ≤ d := grid_minimum h
  have ht := mul_le_mul_of_nonneg_left (under r d H) (sq_nonneg (d:ℝ))
  have he := ht.trans (energy (corrected hd hf hb) (by positivity) (half_block h) (r+1))
  refine (sum_le_sum (fun n hn => h.piece hc hF hn)).trans ?_
  rw [← mul_sum,← mul_sum,mul_assoc (Four.dy q),mul_assoc (2:ℝ)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) (Four.dy_pos q).le)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  exact ((up2 4 2 (by norm_num) (by norm_num)).mul
    ((upDy q).mul ((upBase le_rfl).mul (up2Pow 27)))).le
    (downDy 41) (by have := h.fee;norm_num only [Nat.cast_ofNat];omega)

#print axioms Mesh.piece
#print axioms under
#print axioms Mesh.sum_cost

end EHReflect.Resolution.Radius
