import EHReflect.Board

/-! One finite tag space for all three rows. The scale is paid once.
The extra factor two cancels the two orders of the middle semiprime. -/
noncomputable section
namespace EHReflect.Arithmetic
open Limit Filter Topology Set Finset

namespace Board

def frontPay (D : Board) (s : Bool) (z : Label) :=
  if (D.Y s z).length = 1 then D.norm z.1 * D.L * (D.Y s z).prod else 0

def switchPay (D : Board) (d : ℝ) (z : Label) :=
  if (D.B z).length = 2 then
    D.norm z.1 * D.L * 2 * (D.B z).prod * payment d (D.B z) / switchWindow d
  else 0

def front (D : Board) (s : Bool) : Row Label Pair where
  tab := D.table
  w := D.frontPay s
  point := fun z => (word D.L (middle z), word D.L (side (!s) z))

def switched (D : Board) (d : ℝ) : Row Label Pair where
  tab := D.table
  w := D.switchPay d
  point := fun z => (word D.L (side false z), word D.L (side true z))

variable {D : Board} {z : Label} {d : ℝ} {s : Bool}

@[simp] theorem front_first (D : Board) (s : Bool) (z : Label) :
    first ((D.front s).point z) = D.B z := rfl

@[simp] theorem front_last (D : Board) (s : Bool) (z : Label) :
    last ((D.front s).point z) = D.Y (!s) z := rfl

@[simp] theorem switch_choice (D : Board) (d : ℝ) (s : Bool) (z : Label) :
    choice s ((D.switched d).point z) = D.Y s z := by cases s <;> rfl

theorem front_pos (D : Board) (s : Bool) : (D.front s).Pos := by
  intro z hz
  change 0 ≤ D.frontPay s z
  rw [frontPay]
  split
  · exact mul_nonneg (mul_nonneg (D.norm_nonneg _) (L_pos hz).le) (digits_prod _ _).le
  · exact le_rfl

theorem payment_nn (hd : 0 < d) (hd' : d ≤ 1/12) (t : Parts) : 0 ≤ payment d t := by
  rw [payment_eq hd hd']
  by_cases h : Moments.firstVal t ∈ Ioc d (2*d)
  · rw [indicator_of_mem h]
    linarith [h.2]
  · rw [indicator_of_not_mem h]

theorem switch_pos (D : Board) (hd : 0 < d) (hd' : d ≤ 1/12) :
    (D.switched d).Pos := by
  intro z hz
  change 0 ≤ D.switchPay d z
  rw [switchPay]
  split
  · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (D.norm_nonneg _) (L_pos hz).le) (by norm_num)) (digits_prod _ _).le)
      (payment_nn hd hd' _)) (switchWindow_bounds hd hd').1.le
  · exact le_rfl

theorem front_prime (hz : z ∈ D.table) (hw : (D.front s).w z ≠ 0) :
    (reflected s D.X z.1).Prime := by
  apply (Y_one hz s).mp
  by_contra hh
  exact hw (by simp only [front,frontPay,if_neg hh])

theorem front_log (hz : z ∈ D.table) (s : Bool) :
    (D.front s).w z = if (reflected s D.X z.1).Prime then
      D.norm z.1 * Real.log (reflected s D.X z.1) else 0 := by
  change D.frontPay s z = _
  simp only [frontPay,← Y_one hz s]
  split
  · next hh =>
      rw [Y,digits_one (L_pos hz) (side_orders hz s) ((good hz).sides s)
        ((digits_length D.L _).symm.trans hh),List.prod_singleton,part]
      field_simp [(L_pos hz).ne']
      ring
  · rfl

theorem absent (h : Bad D.X) (s : Bool) :
    Holds (D.front s) (fun w => (first w).length ≠ 1) := by
  intro z hz hw h₁
  have hp := (B_one hz).mp h₁
  have hq := front_prime hz hw
  cases s
  · exact bad_noAB h (good hz).central ⟨hp,hq⟩
  · exact bad_noBC h (good hz).central ⟨hp,hq⟩

theorem noPair (h : Bad D.X) (d : ℝ) : Holds (D.switched d) noAtoms := by
  intro z hz _ h₁
  exact bad_noAC h (good hz).central ⟨(Y_one hz false).mp h₁.1,(Y_one hz true).mp h₁.2⟩

theorem exact_link (D : Board) (s : Bool) (b : ℝ) (hd : 0 < d) (hd' : d ≤ 1/12) :
    linked (D.front s) (D.switched d) (choice s) (choice (!s)) b d := by
  unfold linked Row.eval
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  have hJ := (switchWindow_bounds hd hd').1.ne'
  simp only [marked,switch_choice,front_first,front_last,Nat.zero_add,Nat.reduceAdd,
    Nat.factorial_one,Nat.factorial_two,Nat.cast_one,Nat.cast_ofNat]
  change D.switchPay d z * _ * _ = D.frontPay s z * _
  unfold switchPay frontPay
  by_cases hB : (D.B z).length = 2 <;> by_cases hY : (D.Y s z).length = 1 <;>
    simp only [hB,hY,if_pos,if_neg,if_false,if_true,zero_mul,mul_zero,mul_one,one_mul]
  field_simp
  ring

#print axioms exact_link
#print axioms absent
#print axioms noPair
end Board
end EHReflect.Arithmetic
