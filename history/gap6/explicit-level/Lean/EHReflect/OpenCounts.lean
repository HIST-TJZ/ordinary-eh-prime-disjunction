import EHReflect.Prefix
import EHReflect.ModeEval

/-! Eliminating unobserved orders in a rank test or a symmetric test. -/
noncomputable section
namespace EHReflect.Arithmetic
open Finset Limit

theorem least_perm {l k : Parts} (h : l.Perm k) : least l = least k := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [least,least,ih]
  | swap a b l => simp only [least,min_left_comm a b]
  | trans _ _ i j => exact i.trans j

theorem square_perm {l k : Parts} (h : l.Perm k) (b : ℝ) : square b l = square b k := by
  rw [square,square,Q_perm h]

variable {L : ℝ} {Y Z : ℕ}

theorem average_sym (hL : 0 < L) {f : Parts → Parts → ℝ}
    (hf : ∀ a b c d, a.Perm c → b.Perm d → f a b = f c d) :
    average L Y Z f = f (parts L Y) (parts L Z) := by
  apply mean_eq
  intro t ht
  apply mean_eq
  intro w hw
  exact hf _ _ _ _ (digits_perm hL ht) (digits_perm hL hw)

def selectRank (r : ℕ) (f g : Parts → ℝ) (x z : Parts) :=
  if x.length = r then (r.factorial:ℝ) * x.prod * f x * g z else 0

theorem average_rank (hL : 0 < L) (r : ℕ) (f g : Parts → ℝ)
    (hg : ∀ x z, x.Perm z → g x = g z) :
    average L Y Z (selectRank r f g) = ranked L r Y f * g (parts L Z) := by
  rw [average,ranked,← mean_gate,← mean_right]
  apply mean_congr
  intro t _
  apply mean_eq
  intro w hw
  rw [selectRank,hg _ _ (digits_perm hL hw),digits_length]
  split <;> ring

namespace Mode
variable {o : Mode} {D : Board}

theorem count_add (o : Mode) (D : Board) (f g : ℕ → ℕ → ℝ) :
    o.count D (fun Y Z => f Y Z + g Y Z) = o.count D f + o.count D g := by
  simp only [count,mul_add,sum_add_distrib]

theorem count_sym (ho : o.Allowed) (D : Board) (f : Parts → Parts → ℝ)
    (hf : ∀ a b c d, a.Perm c → b.Perm d → f a b = f c d) :
    (o.row D).eval (fun w => f (o.a w) (o.c w)) =
      o.count D fun Y Z => f (parts D.L Y) (parts D.L Z) :=
  (flatten ho D f).trans (count_congr _ _ fun _ _ _ _ hL => average_sym hL hf)

theorem count_rank (ho : o.Allowed) (D : Board) (r : ℕ) (f g : Parts → ℝ)
    (hg : ∀ x z, x.Perm z → g x = g z) :
    (o.row D).eval (fun w => selectRank r f g (o.a w) (o.c w)) =
      o.count D fun Y Z => ranked D.L r Y f * g (parts D.L Z) :=
  (flatten ho D _).trans (count_congr _ _ fun _ _ _ _ hL => average_rank hL _ _ _ hg)

theorem count_marked (ho : o.Allowed) (D : Board) (b : ℝ) (k : ℕ) (f : Parts → ℝ) :
    (o.row D).eval (marked o.a o.c b k f) =
      o.count D fun Y Z => ranked D.L (k+1) Y f * sieve D.L (sieveProfile b) Z ^ 2 :=
  count_rank ho D _ f (square b) fun _ _ h => square_perm h b

theorem count_third (D : Board) (s : Bool) (b ρ : ℝ) :
    (D.front s).eval ((tiny ρ).indicator (third b)) =
      (direct s).count D fun Y Z => ranked D.L 3 Y List.prod *
        (if least (parts D.L Z) < ρ then sieve D.L (sieveProfile b) Z ^ 2 else 0) := by
  let g := fun z : Parts => if least z < ρ then square b z else 0
  have he : (tiny ρ).indicator (third b) =
      fun w => selectRank 3 List.prod g (first w) (last w) := by
    funext w
    by_cases hh : least (last w) < ρ
    · rw [Set.indicator_of_mem (show w ∈ tiny ρ from hh)]
      simp only [third,marked,selectRank,g,hh,if_true,Nat.reduceAdd]
    · rw [Set.indicator_of_not_mem (show w ∉ tiny ρ from hh)]
      simp only [selectRank,g,if_neg hh,mul_zero,ite_self]
  rw [he]
  apply count_rank (o:=direct s) trivial D 3 List.prod g
  intro x z h
  simp only [g,least_perm h,square_perm h]

theorem count_mixed {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/12) (D : Board) (j k : ℕ) :
    (D.switched d).eval (mixed j k) =
      (reverse false d).count D fun Y Z =>
        sieve D.L (Four.approximant j) Y * sieve D.L (Four.approximant k) Z :=
  count_sym (o:=reverse false d) ⟨hd,hd'⟩ D
    (fun x z => Q (Four.approximant j) x * Q (Four.approximant k) z)
    fun _ _ _ _ h h' => congrArg₂ (· * ·) (Q_perm h _) (Q_perm h' _)

theorem count_tail {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/12) (D : Board) (j k : ℕ) (ρ : ℝ) :
    (D.switched d).eval ({w | inner w < ρ}.indicator fun w => |mixed j k w|) =
      (reverse false d).count D fun Y Z =>
        if min (least (parts D.L Y)) (least (parts D.L Z)) < ρ then
          |sieve D.L (Four.approximant j) Y * sieve D.L (Four.approximant k) Z| else 0 := by
  let f := fun x z : Parts => if min (least x) (least z) < ρ then
      |Q (Four.approximant j) x * Q (Four.approximant k) z| else 0
  have he : ({w | inner w < ρ}.indicator fun w => |mixed j k w|) =
      fun w => f (first w) (last w) := by
    funext w
    by_cases h : inner w < ρ
    · rw [Set.indicator_of_mem (show w ∈ {w | inner w < ρ} from h)]
      exact (if_pos h).symm
    · rw [Set.indicator_of_not_mem (show w ∉ {w | inner w < ρ} from h)]
      exact (if_neg h).symm
  rw [he]
  apply count_sym (o:=reverse false d) ⟨hd,hd'⟩ D f
  intro a b c e h h'
  simp only [f,least_perm h,least_perm h',Q_perm h,Q_perm h']

#print axioms count_marked
#print axioms count_third
#print axioms count_mixed
#print axioms count_tail
end Mode
end EHReflect.Arithmetic
