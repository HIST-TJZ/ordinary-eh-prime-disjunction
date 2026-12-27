import EHReflect.PrimeOrders
import Mathlib.Data.Finset.Sigma

/-! Common arithmetic support. We allow further restrictions of the central
interval and an arbitrary nonnegative scalar, identical on the two sides
of every switch. -/
noncomputable section
namespace EHReflect.Arithmetic
open Filter Topology Set Finset Limit

def reflected (s : Bool) (X n : ℕ) := if s then X+2-n else X-n

structure Valid (X n : ℕ) : Prop where
  large : 18 ≤ X
  central : Central X n
  base : Squarefree n
  sides : ∀ s, Squarefree (reflected s X n)

structure Board where
  X : ℕ
  domain : Finset ℕ
  scale : ℝ
  valid : ∀ n ∈ domain, Valid X n
  nn : 0 ≤ scale

abbrev Label := Σ _ : ℕ, List ℕ × List ℕ × List ℕ

def middle (z : Label) : List ℕ := z.2.1
def side (s : Bool) (z : Label) : List ℕ := if s then z.2.2.2 else z.2.2.1

def choice (s : Bool) : Pair → Parts := if s then last else first

theorem choice_facing (s : Bool) : Facing (choice s) (choice (!s)) := by
  cases s
  · exact forwardFacing
  · exact reverseFacing

namespace Board

def L (D : Board) := Real.log D.X

def table (D : Board) : Finset Label :=
  D.domain.sigma fun n => orders n ×ˢ (orders (D.X-n) ×ˢ orders (D.X+2-n))

def norm (D : Board) (n : ℕ) := D.scale /
  ((orders n).card * (orders (D.X-n)).card * (orders (D.X+2-n)).card : ℝ)

def B (D : Board) (z : Label) := digits D.L (middle z)
def Y (D : Board) (s : Bool) (z : Label) := digits D.L (side s z)

variable {D : Board} {z : Label} {n : ℕ}

theorem in_table : z ∈ D.table ↔ z.1 ∈ D.domain ∧ middle z ∈ orders z.1 ∧
    side false z ∈ orders (D.X-z.1) ∧ side true z ∈ orders (D.X+2-z.1) := by
  simp only [table,Finset.mem_sigma,Finset.mem_product,middle,side,Bool.false_eq_true,if_false,if_true]

theorem good (hz : z ∈ D.table) : Valid D.X z.1 := D.valid _ (in_table.mp hz).1
theorem mid_orders (hz : z ∈ D.table) : middle z ∈ orders z.1 := (in_table.mp hz).2.1
theorem side_orders (hz : z ∈ D.table) (s : Bool) :
    side s z ∈ orders (reflected s D.X z.1) := by
  cases s
  · exact (in_table.mp hz).2.2.1
  · exact (in_table.mp hz).2.2.2

theorem L_pos (hz : z ∈ D.table) : 0 < D.L := by
  have hh := (good hz).large
  exact Real.log_pos (by exact_mod_cast (show 1 < D.X by omega))

theorem norm_nonneg (D : Board) (n : ℕ) : 0 ≤ D.norm n := by
  apply div_nonneg D.nn
  positivity

theorem B_sum (hz : z ∈ D.table) : (D.B z).sum = part D.L z.1 :=
  digits_sum (L_pos hz) (mid_orders hz) (good hz).base

theorem Y_sum (hz : z ∈ D.table) (s : Bool) :
    (D.Y s z).sum = part D.L (reflected s D.X z.1) :=
  digits_sum (L_pos hz) (side_orders hz s) ((good hz).sides s)

theorem B_one (hz : z ∈ D.table) : (D.B z).length = 1 ↔ z.1.Prime := by
  rw [B,digits_length]
  exact orders_one (mid_orders hz) (good hz).base

theorem Y_one (hz : z ∈ D.table) (s : Bool) :
    (D.Y s z).length = 1 ↔ (reflected s D.X z.1).Prime := by
  rw [Y,digits_length]
  exact orders_one (side_orders hz s) ((good hz).sides s)

#print axioms B_one
#print axioms Y_one
end Board
end EHReflect.Arithmetic
