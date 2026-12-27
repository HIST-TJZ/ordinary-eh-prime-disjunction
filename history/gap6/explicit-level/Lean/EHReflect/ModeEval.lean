import EHReflect.TwoOrders

/-! Exact sums for the two directions. The prime in the second sum
is n/p and is weighted by log(n/p). -/
noncomputable section
namespace EHReflect.Arithmetic
open Finset Limit

namespace Board
theorem switch_eval (D : Board) (s : Bool) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/12)
    (f : Parts → Parts → ℝ) :
    (D.switched d).eval (fun w => f (choice s w) (choice (!s) w)) =
    D.scale * ∑ n ∈ D.domain, markMass D.L d n *
      average D.L (reflected s D.X n) (reflected (!s) D.X n) f := by
  let g := fun z : Label => middleMass D.L d (middle z) * f (D.Y s z) (D.Y (!s) z)
  have he : (D.switched d).eval (fun w => f (choice s w) (choice (!s) w)) =
      ∑ z ∈ D.table, D.norm z.1 * g z := by
    apply sum_congr rfl
    intro z _
    simp only [switch_choice,g]
    change D.switchPay d z * _ = _
    simp only [switchPay,B,digits_length,middleMass]
    split <;> ring
  rw [he,table_eval]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hL : 0 < D.L := Real.log_pos (by exact_mod_cast
    (show 1 < D.X by have := (D.valid n hn).large; omega))
  rw [← mean_middle (D.valid n hn).base hL hd hd']
  cases s <;> simp only [g,Y,middle,side,reflected,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_true,if_false,average,mean_mul,mean_right]
  congr 1
  exact mean_comm _ _ (fun a c => f (digits D.L c) (digits D.L a))

#print axioms switch_eval
end Board

inductive Mode
  | direct (s : Bool)
  | reverse (s : Bool) (d : ℝ)

namespace Mode

def Allowed : Mode → Prop
  | .direct _ => True
  | .reverse _ d => 0 < d ∧ d ≤ 1/12

def loss : Mode → ℝ
  | .direct _ => 0
  | .reverse _ d => 2*d

def row : Mode → Board → Row Label Pair
  | .direct s, D => D.front s
  | .reverse _ d, D => D.switched d

def a : Mode → Pair → Parts
  | .direct _ => first
  | .reverse s _ => choice s

def c : Mode → Pair → Parts
  | .direct _ => last
  | .reverse s _ => choice (!s)

def Y : Mode → ℕ → ℕ → ℕ
  | .direct _ => fun _ n => n
  | .reverse s _ => reflected s

def Z : Mode → ℕ → ℕ → ℕ
  | .direct s => reflected (!s)
  | .reverse s _ => reflected (!s)

def mass : Mode → Board → ℕ → ℝ
  | .direct s, D, n => if (reflected s D.X n).Prime then Real.log (reflected s D.X n) else 0
  | .reverse _ d, D, n => markMass D.L d n

def count (o : Mode) (D : Board) (F : ℕ → ℕ → ℝ) :=
  D.scale * ∑ n ∈ D.domain, o.mass D n * F (o.Y D.X n) (o.Z D.X n)

variable {o : Mode}
theorem flatten (ho : o.Allowed) (D : Board) (f : Parts → Parts → ℝ) :
    (o.row D).eval (fun w => f (o.a w) (o.c w)) =
      o.count D (fun Y Z => average D.L Y Z f) := by
  cases o with
  | direct s => exact D.front_eval s f
  | reverse s d => exact D.switch_eval s ho.1 ho.2 f

theorem goodY (o : Mode) {X n : ℕ} (h : Valid X n) : Squarefree (o.Y X n) := by
  cases o with
  | direct _ => exact h.base
  | reverse s _ => exact h.sides s

theorem goodZ (o : Mode) {X n : ℕ} (h : Valid X n) : Squarefree (o.Z X n) := by
  cases o <;> exact h.sides _

theorem count_congr (o : Mode) (D : Board) {f g : ℕ → ℕ → ℝ}
    (h : ∀ Y Z, Squarefree Y → Squarefree Z → 0 < D.L → f Y Z = g Y Z) :
    o.count D f = o.count D g := by
  unfold count
  congr 1
  apply sum_congr rfl
  intro n hn
  have hv := D.valid n hn
  have hL : 0 < D.L := Real.log_pos (by exact_mod_cast
    (show 1 < D.X by have := hv.large; omega))
  rw [h _ _ (o.goodY hv) (o.goodZ hv) hL]

#print axioms flatten
end Mode
end EHReflect.Arithmetic
