import EHReflect.OppMove

/-! Expand the quadratic and cubic tests on the alternate list of factors. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Limit Finset Filter Topology MeasureTheory Moments
open scoped ContDiff

variable {o : Mode}

theorem flipped_marked (ho : o.Allowed) (D : Board) (b : ℝ) (k : ℕ) (f : Parts → ℝ) :
    (o.row D).eval (marked o.c o.a b k f) =
    o.count D fun Y Z => ranked D.L (k+1) Z f * sieve D.L (sieveProfile b) Y ^ 2 := by
  let G := selectRank (k+1) f (square b)
  have h := Mode.flatten ho D (fun x y => G y x)
  refine h.trans (o.count_congr _ ?_)
  intro Y Z _ _ hL
  have he : average D.L Y Z (fun x y => G y x) = average D.L Z Y G :=
    mean_comm Y Z (fun t w => G (digits D.L w) (digits D.L t))
  rw [he,show G = selectRank (k+1) f (square b) from rfl,
    average_rank hL _ _ _ (fun _ _ h => square_perm h b)]
  rfl

def flipMoment (o : Mode) (D : Board) (b : ℝ) (k j : ℕ) (f : Parts → ℝ) :=
  o.count D fun Y Z => (prefixSum D.L k Z fun x T => f (topUp x) * completed D.L j T) *
    sieve D.L (sieveProfile b) Y ^ 2

theorem flipped_quad (ho : o.Allowed) (D : Board) (b : ℝ) (k : ℕ) (f : Parts → ℝ) :
    (o.row D).eval (quadRow o.c o.a b k f) = o.flipMoment D b k 2 f := by
  rw [quadRow,Row.add,flipped_marked ho,flipped_marked ho,← count_add,flipMoment]
  apply count_congr
  intro Z Y _ hY hL
  rw [← add_mul,ranked_quad hY hL k f]

theorem flipped_cube (ho : o.Allowed) (D : Board) (b : ℝ) (k : ℕ) (f : Parts → ℝ) :
    (o.row D).eval (cubeRow o.c o.a b k f) = o.flipMoment D b k 3 f := by
  rw [cubeRow,Row.add,Row.add,flipped_marked ho,flipped_marked ho,flipped_marked ho,
    ← count_add,← count_add,flipMoment]
  apply count_congr
  intro Z Y _ hY hL
  rw [← add_mul,← add_mul,ranked_cube hY hL k f]


#print axioms flipped_marked
#print axioms flipped_quad
#print axioms flipped_cube
end EHReflect.Arithmetic.Mode
