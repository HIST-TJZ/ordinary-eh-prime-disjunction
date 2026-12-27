import EHReflect.LocalReady

/-! The square of the marked dyadic radius cancels both scale denominators in one half of a rectangle. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short SizedLimit

variable {X n : ℕ} {o : Mode} {r : ℝ}

theorem income (h : PairRoom o X r) (hC : Guard X (101/50))
    (hr : 5*r ≤ Four.width n) (hb : Bills X r n) (hl : 2 ≤ Four.width n*Real.log X)
    (hp : 2*(1/2-Four.width n/2)+3*r ≤ 1-o.loss-r)
    (i j : ℕ) (s : Bool) :
    r^2*((dy j)^2 * o.count (board X) (pairHalf X r (approximant n) i j s)) ≤ 2^21 := by
  let F := approximant n
  let w := 1/2-Four.width n/2
  let J := boost X (bandTop r i) 1 F
  let b := bandFloor X r j
  have h₀ := h.bands.pos
  have h₁ := h.bands.window
  have hz : Sized X 1 := (floor_size h₁).up (floor_size h₁).le le_rfl
  have hf' : PrefixBound (fun _ => 1) 0 1 :=
    ⟨fun _ => zero_le_one,zero_le_one,fun _ _ _ => (abs_one.le)⟩
  have hh := ready h₁ hz (bandTop_pos h₀ i) (bandTop_le h₀ i) h₀ hr hb hl
  have hw : ∀ x : Parts, x.length = 0 → inBox x → (1:ℝ) ≠ 0 →
      x.sum+(bandTop r i+2*w)+2*b ≤ 1-o.loss-r := by
    intro x hx _ _
    rw [List.length_eq_zero_iff.mp hx,List.sum_nil]
    unfold b w
    linarith only [hp,bandTop_le h₀ i,h.bands.le j]
  have hu := incomeBound hh h.stage hC (h.bands.size j) hf' hw s
  have he : J.income s (fun _ => 1) b o X 0 =
      o.count (board X) (pairHalf X r (approximant n) i j s) := by
    rw [Batch.income,Mode.charge_empty]
    apply congrArg (o.count (board X))
    funext Y Z
    cases s <;> simp only [pairHalf,Batch.outcome,if_true,Bool.false_eq_true,if_false,one_mul] <;> rfl
  have hz' : probe X 0 (fun _ => 1) = 1 := by simp [probe,words,probeWt,digits]
  rw [← he]
  rw [hz',mul_one,one_mul] at hu
  apply le_trans _ (show r^2*(2*(3*(32768/r)*(4*(101/50)/r))+1) ≤ 2^21 by
    have ht : r^2 ≤ 1 := pow_le_one₀ h₀.le h.bands.small.le
    rw [mul_add,mul_one,show r^2*(2*(3*(32768/r)*(4*(101/50)/r))) =
      2*3*32768*4*(101/50) by field_simp;ring]
    linarith only [ht])
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg (dy j))).trans ?_
  rw [mul_add]
  apply add_le_add
  · have hs : 0 ≤ 3*((32768:ℝ)/r) := by positivity
    rw [mul_left_comm ((dy j)^2),mul_left_comm ((dy j)^2)]
    exact mul_le_mul h.ratio (mul_le_mul_of_nonneg_left
      (bandFloor_ratio h.bands hC.pos.le j) hs) (by have := (h.bands.size j).pos; positivity)
      (by norm_num)
  · exact (mul_le_mul_of_nonneg_left hb.error (sq_nonneg (dy j))).trans
      (by rw [mul_one]; exact pow_le_one₀ (dy_pos j).le (dy_le j))

#print axioms income

end EHReflect.Resolution.Localize
