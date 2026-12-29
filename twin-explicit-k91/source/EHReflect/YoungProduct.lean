import EHReflect.OppConclusion

/-! A square completion keeps the factor product until the fine second moment is formed. -/
noncomputable section
namespace EHReflect.Resolution.Quadratic
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Opposite Support

variable {a t f τ b W : ℝ} {w : Pair} {β : Type*}

theorem product_square {x y : ℝ} (hW : 0 < W) :
    6*x*y ≤ W*(6*x*x) + (2/W)*y^2 := by
  have h := sq_nonneg (2*W*x - y)
  have h' := sq_nonneg y
  field_simp
  rw [le_div_iff₀ hW]
  linarith only [h,h']

theorem rough (hf : 0 < f) (hf' : f ≤ τ) (hτ : τ ≤ 1)
    (hW : 0 < W) (hw : τ ≤ least (last w)) (hb : b ≤ least (first w))
    (hℓ : (first w).length = 3) (a : ℝ) :
    Opposite.wide a w ≤ W*third f w + (2/W)*Speed.upper a τ b w := by
  have he : w ∈ {w | τ ≤ least (last w) ∧ b ≤ least (first w)} := ⟨hw,hb⟩
  have h := product_square (x:=(first w).prod) (y:=square a (last w)) hW
  rw [Opposite.wide,third,marked,marked,if_pos (show (first w).length = 2+1 from hℓ),
    if_pos (show (first w).length = 2+1 from hℓ),square_rough hf (hf'.trans hτ) (hf'.trans hw),
    Speed.upper,Speed.gain,indicator_of_mem he]
  norm_num [Nat.factorial]
  convert h using 1
  simp only [square,testFour]
  ring

theorem bound (a t : ℝ) (w : Pair) : trimmed a t w ≤ Opposite.wide a w := by
  rw [identity]
  exact mul_le_of_le_one_left (wide_nn _ _) (clip_le _ _)

theorem point (hf : 0 < f) (hf' : f ≤ τ) (hτ : τ ≤ 1) (ht : 0 < t)
    (hb : 0 < b) (hb' : b ≤ 1) (hc : 4*b ≤ t) (hW : 0 < W)
    (h₁ : |(first w).sum-1| ≤ 1) :
    trimmed a t w ≤ (tiny τ).indicator (Opposite.wide a) w +
      (W*third f w + (2/W)*Speed.upper a τ b w) := by
  have hx : 0 ≤ (tiny τ).indicator (Opposite.wide a) w := indicator_nonneg
    (fun _ _ => wide_nn _ _) _
  have hz := mul_nonneg hW.le (third_pos f w)
  have hu := mul_nonneg (show 0 ≤ 2/W by positivity) (Speed.upper_nn a τ b w)
  have hm := add_nonneg hx (add_nonneg hz hu)
  by_cases ho : w ∈ tiny τ
  · rw [indicator_of_mem ho]
    exact (bound _ _ _).trans (le_add_of_nonneg_right (add_nonneg hz hu))
  have hw : τ ≤ least (last w) := le_of_not_gt ho
  by_cases hℓ : (first w).length = 3
  · have h := (threeProd (show posList (first w) from w.1.2) hℓ
      (by linarith only [(abs_le.mp h₁).2]) hb hb').2
    rcases h with h|h
    · exact (bound _ _ _).trans ((rough hf hf' hτ hW hw h hℓ _).trans
        (le_add_of_nonneg_left hx))
    rw [identity,clip_zero ht (h.trans hc),zero_mul]
    exact hm
  have he : trimmed a t w = 0 := by
    rw [trimmed,marked,if_neg (show (first w).length ≠ 2+1 from hℓ)]
  rw [he]
  exact hm

theorem sum_bound {R : Row β Pair} (hp : R.Pos)
    (hs : Holds R (fun w => |(first w).sum-1| ≤ 1))
    (hf : 0 < f) (hf' : f ≤ τ) (hτ : τ ≤ 1) (ht : 0 < t)
    (hb : 0 < b) (hb' : b ≤ 1) (hc : 4*b ≤ t) (hW : 0 < W) (x : ℝ) :
    R.eval (trimmed x t) ≤ R.eval ((tiny τ).indicator (Opposite.wide x)) +
      (W*R.eval (third f) + (2/W)*R.eval (Speed.upper x τ b)) := by
  rw [← Row.smul,← Row.smul,← Row.add,← Row.add]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hw : R.w i = 0
  · rw [hw,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (point hf hf' hτ ht hb hb' hc hW (hs i hi hw)) (hp i hi)

#print axioms product_square
#print axioms rough
#print axioms bound
#print axioms point
#print axioms sum_bound

end EHReflect.Resolution.Quadratic
