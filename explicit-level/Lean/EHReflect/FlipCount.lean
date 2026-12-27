import EHReflect.FlipOpen

/-! The unchanged prime column leaves two independently orderable lists. Read the last column by a prime-ended prefix. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit

variable {o : Mode} {X k : ℕ}

theorem Board.ordered_other (D : Board) (s : Bool) : Ordered (D.front s) last first := by
  apply D.ordered_of_change _ (some (!s)) _ _ rfl
  · intro z
    cases s <;> rfl
  · intro i z
    cases s <;> rfl
  · intro i z
    cases s <;> rfl

theorem Mode.other_order (o : Mode) (D : Board) : Ordered (o.row D) o.c o.a := by
  cases o with
  | direct s => exact D.ordered_other s
  | reverse s d =>
    cases s
    · exact D.ordered_switch d true
    · exact D.ordered_switch d false

theorem Mode.flip_count_prime (ho : o.Allowed) (D : Board) (b : ℝ) (k : ℕ) (f : Parts → ℝ) :
    (o.row D).eval (marked o.c o.a b k f) =
    o.count D fun Y Z =>
      (prefixSum D.L k Z fun x T =>
        if T.Prime then part D.L T * f (part D.L T :: x) else 0) *
      sieve D.L (sieveProfile b) Y ^ 2 := by
  let G := selectRank (k+1) f (square b)
  have h := Mode.flatten ho D (fun x y => G y x)
  refine h.trans (o.count_congr _ ?_)
  intro Y Z _ hZ hL
  have he : average D.L Y Z (fun x y => G y x) = average D.L Z Y G :=
    mean_comm Y Z (fun t w => G (digits D.L w) (digits D.L t))
  rw [he,show G = selectRank (k+1) f (square b) from rfl,
    average_rank hL _ _ _ (fun _ _ h => square_perm h b),ranked_prime hZ hL k f]
  rfl

def Mode.flipCharge (o : Mode) (X k : ℕ) (F : Payoff) :=
  o.count (board X) fun Y Z => prefixSum (Real.log X) k Z fun x T => F x T Y

theorem Mode.Allowed.flip_charge_mono (ho : o.Allowed) {F G : Payoff}
    (h : ∀ x T Z, PrefixRoom X k x T → ResidualInt X T → RealColumn X Z →
      F x T Z ≤ G x T Z) :
    o.flipCharge X k F ≤ o.flipCharge X k G := by
  apply ho.count_mono
  intro Z Y hz hy
  rw [prefix_words hy.sq,prefix_words hy.sq]
  apply sum_le_sum
  intro l hl
  exact mul_le_mul_of_nonneg_left
    (h _ _ _ (hy.room hl) (hy.residual.div (selection_dvd hy.sq.ne_zero hl)) hz)
    (digits_prod _ _).le

theorem Mode.flip_charge_right (o : Mode) (X k : ℕ) (F : Parts → ℕ → ℝ) (G : ℕ → ℝ) :
    o.flipCharge X k (fun x T Z => F x T * G Z) =
    o.count (board X) (fun Y Z => prefixSum (Real.log X) k Z F * G Y) := by
  simp only [flipCharge,prefixSum,sum_mul,mul_assoc]

#print axioms Board.ordered_other
#print axioms Mode.flip_count_prime
end EHReflect.Arithmetic
