import EHReflect.MarkWeight

/-! A nonnegative majorant for the genuinely observed small-coordinate tail. -/
noncomputable section
namespace EHReflect.Resolution.Marked
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four

variable {X Y Z N i j : ℕ} {r : ℝ}

def halfBand (X : ℕ) (r : ℝ) (F : ℝ → ℝ) (i j : ℕ) (s : Bool) (Y Z : ℕ) :=
  if s then energy X r F i Y * roughAt X r j Z
  else roughAt X r j Y * energy X r F i Z

def majorant (X : ℕ) (r : ℝ) (F G : ℝ → ℝ) (i j Y Z : ℕ) :=
  (dy j)^2 * (energy X r F i Y * roughAt X r j Z) +
  (dy i)^2 * (roughAt X r i Y * energy X r G j Z)

theorem majorant_nn (X : ℕ) (r : ℝ) (F G : ℝ → ℝ) (i j Y Z : ℕ) :
    0 ≤ majorant X r F G i j Y Z :=
  add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (Marked.energy_nn _ _ _ _ _) (rough_nn _ _ _ _)))
    (mul_nonneg (sq_nonneg _) (mul_nonneg (rough_nn _ _ _ _) (Marked.energy_nn _ _ _ _ _)))

theorem majorant_le (hr : BandRoom X r) (hY : ResidualInt X Y) (hZ : ResidualInt X Z)
    (hi : InScale X r Y i) (hj : InScale X r Z j) (F G : ℝ → ℝ) :
    |weightAt X 1 F Y * weightAt X 1 G Z| ≤ dy i * dy j * majorant X r F G i j Y Z := by
  simp only [majorant,roughAt,hi.rough hr hY,hj.rough hr hZ,mul_one,one_mul]
  exact pair_am (dy_pos _).le (dy_pos _).le (Marked.energy_nn _ _ _ _ _) (Marked.energy_nn _ _ _ _ _)
    (Marked.square hi hr hY F) (Marked.square hj hr hZ G)

theorem onFringe (hr : BandRoom X r)
    (hc : ∀ T, ResidualInt X T → ∃ i ∈ range N, InScale X r T i)
    (hY : ResidualInt X Y) (hZ : ResidualInt X Z) (F G : ℝ → ℝ) (J : ℕ) :
    pairTail X (bandTop r J/4) F G Y Z ≤
      ∑ z ∈ fringe J N, dy z.1 * dy z.2 * majorant X r F G z.1 z.2 Y Z := by
  have hn (z : ℕ × ℕ) (_ : z ∈ fringe J N) :
      0 ≤ dy z.1 * dy z.2 * majorant X r F G z.1 z.2 Y Z :=
    mul_nonneg (mul_nonneg (dy_pos _).le (dy_pos _).le) (majorant_nn _ _ _ _ _ _ _ _)
  rw [pairTail]
  split
  · rename_i h
    obtain ⟨i,hi,hi'⟩ := hc Y hY
    obtain ⟨j,hj,hj'⟩ := hc Z hZ
    have hz : (i,j) ∈ fringe J N :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,
        (min_lt_iff.mp h).imp (hi'.small hr.pos) (hj'.small hr.pos)⟩
    exact (majorant_le hr hY hZ hi' hj' F G).trans (single_le_sum hn hz)
  · exact sum_nonneg hn

#print axioms majorant_le
#print axioms onFringe

end EHReflect.Resolution.Marked
