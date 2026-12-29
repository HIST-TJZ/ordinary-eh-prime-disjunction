import EHReflect.GridMesh

/-! A nonnegative rank test on the actual row. The geometric approximation is needed only above the common lower cutoff. -/
noncomputable section
namespace EHReflect.Resolution.Lattice
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate Geo

variable {x y : Pair → Parts} {z : Pair} {δ ρ : ℝ} {L a r n : ℕ} {G : ℝ → ℝ}

def tile (x y : Pair → Parts) (δ : ℝ) (L a n : ℕ) (G : ℝ → ℝ) : Pair → ℝ :=
  (4/((n+1).factorial:ℝ)) • marked x y δ n (Grid.tested (Speed.length L a) G)

theorem tile_nn (hxy : Facing x y) (δ : ℝ) (L a n : ℕ) (G : ℝ → ℝ) (z : Pair) :
    0 ≤ tile x y δ L a n G z := by
  have hh : ∀ t, posList t → 0 ≤ Grid.tested (Speed.length L a) G t :=
    fun t ht => mul_nonneg (probeNN _ _ ht) (sq_nonneg _)
  exact mul_nonneg (by positivity) (marked_nn hxy δ n hh z)

theorem tile_pays (hxy : Facing x y) (hb : 0 < δ) (hb' : δ ≤ ρ)
    (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1) (ha : r ≤ 2^a) (G : ℝ → ℝ)
    (hz : ρ ≤ Limit.inner z) (hn : (x z).length=n+1) (hr : n < r) :
    2*(Q G (x z))^2 ≤ tile x y δ L a n G z := by
  have hl := (((upDy L).le hρ le_rfl).trans (hz.trans (hxy z).2.1))
  have hu := (least_ge (Four.dy_le L)).mp hl
  have ht := Speed.lengthCovers (downDy L) ha
  have hp := Speed.probeStrong (r:=r) (M:=Speed.length L a) (by omega) (orderOdd _)
    (hxy z).1 (by omega) (fun t hh => ht.trans (mul_le_mul_of_nonneg_left
      ((half_le_self (Four.dy_pos L).le).trans (hu _ hh)) (Nat.cast_nonneg _)))
  have hy := (hb'.trans hz).trans (hxy z).2.2
  rw [tile,Pi.smul_apply,smul_eq_mul,marked,if_pos hn,square_rough hb (hb'.trans hρ') hy,
    mul_one,Grid.tested,← mul_assoc,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (Q G (x z)))]

theorem split (d : ℕ) (F : ℝ → ℝ) (t : Parts) :
    rankSq F t ≤ 2*(Q (Grid.main d F) t)^2+2*rankSq (Grid.rem d F) t := by
  have he : Q (Grid.main d F) t = Q F t - Q (Grid.rem d F) t := diff_sub _ _ _ _
  rw [he,rankSq,rankSq]
  linarith only [sq_nonneg (Q F t - 2*Q (Grid.rem d F) t)]

#print axioms tile_nn
#print axioms tile_pays
#print axioms split
end EHReflect.Resolution.Lattice
