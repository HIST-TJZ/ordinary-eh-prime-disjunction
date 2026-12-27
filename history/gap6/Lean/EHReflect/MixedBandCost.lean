import EHReflect.BandPoint
import EHReflect.ThirdActual

/-! A common upper bound for a marked square in one column and
a scaled roughness majorant in the other. Both scales may vary. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Four

def pairBudget (B C r : ℝ) := 2*(3*sqConst B * (4*C/r)) + B^2
def pairHalf (X : ℕ) (r : ℝ) (F : ℝ → ℝ) (i j : ℕ) (s : Bool) (Y Z : ℕ) :=
  if s then energyAt X r 1 F i Y * roughAt X r j Z
  else roughAt X r j Y * energyAt X r 1 F i Z

structure PairRoom (o : Mode) (X : ℕ) (r : ℝ) : Prop where
  stage : Stage o X r
  bands : BandRoom X r
  ratio : o.ratio X ≤ 2
  err : Test.totalError r 0 X ≤ 1

variable {X i j : ℕ} {o : Mode} {r C B w : ℝ} {F : ℝ → ℝ}

theorem pairBudget_nn (B : ℝ) (hC : ShieldBound C) (hr : 0 < r) : 0 ≤ pairBudget B C r := by
  have := hC.pos
  unfold pairBudget sqConst
  positivity

theorem PairRoom.income (h : PairRoom o X r) (hC : ShieldBound C)
    (hf : ShortProfile B 1 w F) (hp : 2*w+3*r ≤ 1-o.loss-r)
    (i j : ℕ) (s : Bool) :
    (dy j)^2 * o.count (board X) (pairHalf X r F i j s) ≤ pairBudget B C r := by
  let J := boost X (bandTop r i) 1 F
  let b := bandFloor X r j
  have h₀ := h.bands.pos
  have h₁ := h.bands.window
  have hz : Sized X 1 := (floor_size h₁).up (floor_size h₁).le le_rfl
  have hf' : PrefixBound (fun _ => 1) 0 1 :=
    ⟨fun _ => zero_le_one,zero_le_one,fun _ _ _ => (abs_one.le)⟩
  have hh := boost_ready hf h₁ hz (bandTop_pos h₀ i)
  have hw : ∀ x : Parts, x.length = 0 → inBox x → (1:ℝ) ≠ 0 →
      x.sum+(bandTop r i+2*w)+2*b ≤ 1-o.loss-r := by
    intro x hx _ _
    rw [List.length_eq_zero_iff.mp hx,List.sum_nil]
    unfold b
    linarith only [hp,bandTop_le h₀ i,h.bands.le j]
  have hu := hh.income_le h.stage hC (h.bands.size j) hf' hw s
  have he : J.income s (fun _ => 1) b o X 0 =
      o.count (board X) (pairHalf X r F i j s) := by
    rw [Batch.income,Mode.charge_empty]
    apply congrArg (o.count (board X))
    funext Y Z
    cases s <;> simp only [pairHalf,Batch.outcome,if_true,Bool.false_eq_true,if_false,one_mul] <;> rfl
  have hz' : probe X 0 (fun _ => 1) = 1 := by simp [probe,words,probeWt,digits]
  rw [← he]
  rw [hz',mul_one,one_mul,div_one] at hu
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg (dy j))).trans ?_
  rw [mul_add,pairBudget]
  apply add_le_add
  · have hc := hC.pos
    have hs : 0 ≤ 3*sqConst B := by unfold sqConst; positivity
    rw [mul_left_comm ((dy j)^2),mul_left_comm ((dy j)^2)]
    exact mul_le_mul h.ratio (mul_le_mul_of_nonneg_left
      (bandFloor_ratio h.bands hc.le j) hs) (by have := (h.bands.size j).pos; positivity)
      (by norm_num)
  · rw [mul_left_comm]
    exact mul_le_of_le_one_right (sq_nonneg B)
      ((mul_le_of_le_one_right (sq_nonneg _) h.err).trans (pow_le_one₀ (dy_pos j).le (dy_le j)))

#print axioms PairRoom.income
end EHReflect.Arithmetic
