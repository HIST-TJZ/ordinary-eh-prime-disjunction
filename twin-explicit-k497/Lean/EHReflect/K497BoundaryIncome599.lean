import EHReflect.K497BoundaryReady599
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Short SizedLimit
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {X : ℕ} {B w : ℝ} {F : ℝ→ℝ}
variable {o : Mode}
theorem incomeWide599 (h : PairRoom o X edge) (hC : Guard X (101/50))
    (hF : ShortProfile B 1 w F)
    (hmass : ∀ a:ℝ,0<a→a≤1→(∑ p∈points X a,(1/(p:ℝ))*pulse X a p)≤151/100)
    (hslots : ∀ a : ℝ,∀ p∈points X a,Test.norm X ((boost X a 1 F).slot p)≤(if p=1 then 2 else 600))
    (herror : B^2*Test.totalError edge 0 X≤1)
    (hp : 2*w+3*edge ≤ 1-o.loss-edge)
    (i j : ℕ) (s : Bool) :
    edge^2*((dy j)^2 * o.count (board X) (pairHalf X edge (F) i j s)) ≤ 389 := by
  let J := boost X (bandTop edge i) 1 F
  let b := bandFloor X edge j
  have h₀ := h.bands.pos
  have h₁ := h.bands.window
  have hz : Sized X 1 := (floor_size h₁).up (floor_size h₁).le le_rfl
  have hf' : PrefixBound (fun _ => 1) 0 1 :=
    ⟨fun _ => zero_le_one,zero_le_one,fun _ _ _ => (abs_one.le)⟩
  have hh := readyWide599 hF h₁ hz (bandTop_pos h₀ i) (hmass _ (bandTop_pos h₀ i) ((bandTop_le h₀ i).trans (by norm_num [edge]))) (hslots _)
  have hw : ∀ x : Parts, x.length = 0 → inBox x → (1:ℝ) ≠ 0 →
      x.sum+(bandTop edge i+2*w)+2*b ≤ 1-o.loss-edge := by
    intro x hx _ _
    rw [List.length_eq_zero_iff.mp hx,List.sum_nil]
    unfold b
    linarith only [hp,bandTop_le h₀ i,h.bands.le j]
  have hu := incomeBound hh h.stage hC (h.bands.size j) hf' hw s
  have he : J.income s (fun _ => 1) b o X 0 =
      o.count (board X) (pairHalf X edge (F) i j s) := by
    rw [Batch.income,Mode.charge_empty]
    apply congrArg (o.count (board X))
    funext Y Z
    cases s <;> simp only [pairHalf,Batch.outcome,if_true,Bool.false_eq_true,if_false,one_mul] <;> rfl
  have hz' : probe X 0 (fun _ => 1) = 1 := by simp [probe,words,probeWt,digits]
  rw [← he]
  rw [hz',mul_one,one_mul] at hu
  apply le_trans _ (show edge^2*(2*(3*(8/edge)*(4*(101/50)/edge))+1) ≤ 389 by
    have ht : edge^2 ≤ 1 := pow_le_one₀ h₀.le h.bands.small.le
    rw [mul_add,mul_one,show edge^2*(2*(3*(8/edge)*(4*(101/50)/edge))) =
      2*3*8*4*(101/50) by field_simp;ring]
    linarith only [ht])
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg (dy j))).trans ?_
  rw [mul_add]
  apply add_le_add
  · have hs : 0 ≤ (3:ℝ)*320 := by norm_num
    rw [mul_left_comm ((dy j)^2),mul_left_comm ((dy j)^2)]
    rw [show 8/edge= (320:ℝ) by norm_num [edge]]
    exact mul_le_mul h.ratio (mul_le_mul_of_nonneg_left
      (bandFloor_ratio h.bands hC.pos.le j) hs) (by have := (h.bands.size j).pos; positivity)
      (by norm_num)
  · exact (mul_le_mul_of_nonneg_left herror (sq_nonneg (dy j))).trans
      (by rw [mul_one]; exact pow_le_one₀ (dy_pos j).le (dy_le j))

def wideUnit599 : ℝ := 2*(3*(2:ℝ)*(4*(101/50)/edge))+1

theorem markedIncomeWide599 {o : Mode} (h : PairRoom o X edge) (hC : Guard X (101/50))
    (hF : ShortProfile B 1 w F)
    (hslots : ∀ a : ℝ,∀ p∈points X a,Test.norm X ((boost X a 1 F).slot p)≤(if p=1 then 2 else 600))
    (herror : B^2*Test.totalError edge 0 X≤1)
    (hp : 2*w+3*edge ≤ 1-o.loss-edge) (i j : ℕ) (s : Bool) :
    (dy j)^2 * o.count (board X) (Marked.halfBand X edge (F) i j s) ≤ wideUnit599 := by
  let J := Marked.batch X (bandTop edge i) edge F
  let b := bandFloor X edge j
  have h₀ := h.bands.pos
  have h₁ := h.bands.window
  have hz : Sized X 1 := (floor_size h₁).up (floor_size h₁).le le_rfl
  have hf' : PrefixBound (fun _ => 1) 0 1 :=
    ⟨fun _ => zero_le_one,zero_le_one,fun _ _ _ => (abs_one.le)⟩
  have hh := markedReadyWide599 hF h.bands hz (bandTop_pos h₀ i) (hslots _)
  have hw : ∀ x : Parts, x.length = 0 → inBox x → (1:ℝ) ≠ 0 →
      x.sum+(bandTop edge i+2*w)+2*b ≤ 1-o.loss-edge := by
    intro x hx _ _
    rw [List.length_eq_zero_iff.mp hx,List.sum_nil]
    unfold b
    linarith only [hp,bandTop_le h₀ i,h.bands.le j]
  have hu := incomeBound hh h.stage hC (h.bands.size j) hf' hw s
  have he : J.income s (fun _ => 1) b o X 0 =
      o.count (board X) (Marked.halfBand X edge F i j s) := by
    rw [Batch.income,Mode.charge_empty]
    apply congrArg (o.count (board X))
    funext Y Z
    cases s <;> simp only [Marked.halfBand,Batch.outcome,if_true,Bool.false_eq_true,if_false,one_mul] <;> rfl
  have hz' : probe X 0 (fun _ => 1) = 1 := by simp [probe,words,probeWt,digits]
  rw [← he]
  rw [hz',mul_one,one_mul] at hu
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg (dy j))).trans ?_
  rw [mul_add,wideUnit599]
  apply add_le_add
  · have hc := hC.pos
    have hs : 0 ≤ 3*(2:ℝ) := by norm_num
    rw [mul_left_comm ((dy j)^2),mul_left_comm ((dy j)^2)]
    exact mul_le_mul h.ratio (mul_le_mul_of_nonneg_left
      (bandFloor_ratio h.bands hc.le j) hs) (by have := (h.bands.size j).pos; positivity)
      (by norm_num)
  · exact (mul_le_mul_of_nonneg_left herror (sq_nonneg (dy j))).trans
      (by rw [mul_one]; exact pow_le_one₀ (dy_pos j).le (dy_le j))


#print axioms incomeWide599
#print axioms markedIncomeWide599
end EHReflect.Resolution.K497
