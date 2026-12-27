import EHReflect.GridTolerance

/-! Control the full residual by the ordinary reference projection with an independently chosen finite-rank tolerance. -/
noncomputable section
namespace EHReflect.Resolution.Lattice
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {x y : Pair → Parts} {ρ τ : ℝ} {L d : ℕ} {F : ℝ → ℝ}

theorem residual_cost (h : Down 2 ρ (-L)) :
    Sharp.allowance / (ρ/400) * (Four.dy (L+32))^2 ≤ Four.dy (L+33) := by
  have h₁ := h.div (up2 400 9 (by norm_num) (by norm_num)) (by norm_num)
  have h₂ := (up2 Sharp.allowance 5 Sharp.allowNN (by norm_num [Sharp.allowance])).div h₁
  exact (h₂.mul ((upDy (L+32)).pow 2)).le (downDy (L+33))
    (by norm_num only [Nat.cast_ofNat];omega)

theorem residual_event (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (ht : UpperRanks v R x y (ρ/400) τ Sharp.allowance)
    (hs : unitRows v R x) (hp : ∀ᶠ i in (v : Filter ℕ), (R i).Pos) (ha : Facing x y)
    (hb : 0 < τ) (hu : τ ≤ ρ/400)
    (h : Jet (Icc 0 1) 1 (Four.dy (L+32)) (Grid.rem d F)) :
    ∀ᶠ i in (v : Filter ℕ), (R i).eval
      (Speed.gain ρ (ρ/400) x y (rankSq (Grid.rem d F))) ≤ Four.dy (L+32) := by
  have h₀ := hρ.pos
  have hv := tolerance (g:=rankSq (Grid.rem d F)) ht hs hp ha Sharp.allowNN (by positivity)
    (by linarith only [hρ',h₀]) (by positivity) h₀ hρ' (by linarith only [hu])
    ((Q_cont h.cont).pow 2) (fun _ => sq_nonneg _) (Grid.rem_reference h (half_pos h₀) _)
    _ (Four.dy_pos (L+33))
  filter_upwards [hv] with i hi
  refine (hi.trans (add_le_add (residual_cost hρ) le_rfl)).trans_eq ?_
  rw [show L+33=L+32+1 by omega,Four.dy_succ,Four.low]
  ring

theorem budget {x : ℝ} (hx : x ≤ Four.dy (L+31)+2*Four.dy (L+32)) :
    price L*x ≤ 1/16 := by
  have hc := (upDy (L+31)).add
    ((up2 2 1 (by norm_num) (by norm_num)).mul (upDy (L+32)))
  have h := (up2Pow (L+25)).mul hc
  refine (mul_le_mul_of_nonneg_left hx (price_pos L).le).trans ?_
  exact (h.raise (b:=-4) (by omega)).hi.trans (by norm_num)

#print axioms residual_cost
#print axioms residual_event
#print axioms budget
end EHReflect.Resolution.Lattice
