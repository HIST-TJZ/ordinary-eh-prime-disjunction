import EHReflect.MarkCost
import EHReflect.MarkPair

/-! One marked square paired with a separately scaled roughness test. -/
noncomputable section
namespace EHReflect.Resolution.Marked
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four SizedLimit

variable {X i j : ℕ} {o : Mode} {r C B w D₁ K H : ℝ} {F : ℝ → ℝ}

theorem income (h : PairRoom o X r) (hC : Guard X C)
    (hf : ShortProfile B 1 w F)
    (hK : SmoothCost 7 K F) (hD : SmoothCost 1 D₁ F) (hH : SmoothCost 2 H F) (hscale : r*H ≤ D₁)
    (hpre : 132*K ≤ Real.log (pre X))
    (herr : B^2*Test.totalError r 0 X ≤ 1) (hp : 2*w+3*r ≤ 1-o.loss-r)
    (i j : ℕ) (s : Bool) :
    (dy j)^2 * o.count (board X) (halfBand X r F i j s) ≤ unitCost D₁ C r := by
  let J := batch X (bandTop r i) r F
  let b := bandFloor X r j
  have h₀ := h.bands.pos
  have h₁ := h.bands.window
  have hz : Sized X 1 := (floor_size h₁).up (floor_size h₁).le le_rfl
  have hf' : PrefixBound (fun _ => 1) 0 1 :=
    ⟨fun _ => zero_le_one,zero_le_one,fun _ _ _ => (abs_one.le)⟩
  have hh := Marked.ready hf h.bands hz (bandTop_pos h₀ i) hK hD hH hscale hpre
  have hw : ∀ x : Parts, x.length = 0 → inBox x → (1:ℝ) ≠ 0 →
      x.sum+(bandTop r i+2*w)+2*b ≤ 1-o.loss-r := by
    intro x hx _ _
    rw [List.length_eq_zero_iff.mp hx,List.sum_nil]
    unfold b
    linarith only [hp,bandTop_le h₀ i,h.bands.le j]
  have hu := incomeBound hh h.stage hC (h.bands.size j) hf' hw s
  have he : J.income s (fun _ => 1) b o X 0 =
      o.count (board X) (halfBand X r F i j s) := by
    rw [Batch.income,Mode.charge_empty]
    apply congrArg (o.count (board X))
    funext Y Z
    cases s <;> simp only [halfBand,Batch.outcome,if_true,Bool.false_eq_true,if_false,one_mul] <;> rfl
  have hz' : probe X 0 (fun _ => 1) = 1 := by simp [probe,words,probeWt,digits]
  rw [← he]
  rw [hz',mul_one,one_mul] at hu
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg (dy j))).trans ?_
  rw [mul_add,unitCost]
  apply add_le_add
  · have hc := hC.pos
    have hs : 0 ≤ 3*SizedLimit.cap D₁ := by unfold SizedLimit.cap; positivity
    rw [mul_left_comm ((dy j)^2),mul_left_comm ((dy j)^2)]
    exact mul_le_mul h.ratio (mul_le_mul_of_nonneg_left
      (bandFloor_ratio h.bands hc.le j) hs) (by have := (h.bands.size j).pos; positivity)
      (by norm_num)
  · exact (mul_le_mul_of_nonneg_left herr (sq_nonneg (dy j))).trans
      (by rw [mul_one]; exact pow_le_one₀ (dy_pos j).le (dy_le j))

#print axioms income


end EHReflect.Resolution.Marked
