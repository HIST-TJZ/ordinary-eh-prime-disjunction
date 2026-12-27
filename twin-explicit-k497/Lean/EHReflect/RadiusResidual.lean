import EHReflect.RadiusMesh

/-! Only the approximation residual uses the pointwise maximum D. Its tolerance is chosen independently of moment precision. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {x y : Pair → Parts} {ρ τ : ℝ} {L d : ℕ} {F : ℝ → ℝ}

theorem residual_cost (h : Down 2 ρ (-L)) :
    Sharp.allowance / (ρ/400) * (Four.dy (L+64))^2 ≤ Four.dy (L+65) := by
  have h₁ := h.div (up2 400 9 (by norm_num) (by norm_num)) (by norm_num)
  have h₂ := (up2 Sharp.allowance 5 Sharp.allowNN (by norm_num [Sharp.allowance])).div h₁
  exact (h₂.mul ((upDy (L+64)).pow 2)).le (downDy (L+65))
    (by norm_num only [Nat.cast_ofNat];omega)

theorem residual_event (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (ht : UpperRanks v R x y (ρ/400) τ Sharp.allowance)
    (hs : unitRows v R x) (hp : ∀ᶠ i in (v : Filter ℕ), (R i).Pos) (ha : Facing x y)
    (hb : 0 < τ) (hu : τ ≤ ρ/400)
    (h : Jet (Icc 0 1) 1 (Four.dy (L+64)) (Grid.rem d F)) :
    ∀ᶠ i in (v : Filter ℕ), (R i).eval
      (Speed.gain ρ (ρ/400) x y (rankSq (Grid.rem d F))) ≤ Four.dy (L+64) := by
  have h₀ := hρ.pos
  have hv := Lattice.tolerance (g:=rankSq (Grid.rem d F)) ht hs hp ha Sharp.allowNN (by positivity)
    (by linarith only [hρ',h₀]) (by positivity) h₀ hρ' (by linarith only [hu])
    ((Q_cont h.cont).pow 2) (fun _ => sq_nonneg _) (Grid.rem_reference h (half_pos h₀) _)
    _ (Four.dy_pos (L+65))
  filter_upwards [hv] with i hi
  refine (hi.trans (add_le_add (residual_cost hρ) le_rfl)).trans_eq ?_
  rw [show L+65=L+64+1 by omega,Four.dy_succ,Four.low]
  ring

def multiplier : ℝ := (2:ℝ)^35

theorem positive : 0 < multiplier := by unfold multiplier; positivity

theorem budget {x : ℝ} (hx : x ≤ Four.dy 40+2*(↑((2:ℕ)^L):ℝ)*Four.dy (L+64)) :
    multiplier*x ≤ 1/16 := by
  have h : 2*(↑((2:ℕ)^L):ℝ)*Four.dy (L+64) = (2:ℝ)*Four.dy 64 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Four.dy,pow_add,← mul_assoc,mul_assoc 2 (2^L),
      ← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,mul_one,Four.dy]
  rw [h] at hx
  exact (mul_le_mul_of_nonneg_left hx positive.le).trans (by norm_num [multiplier,Four.dy])

#print axioms residual_cost
#print axioms residual_event
#print axioms positive
#print axioms budget

end EHReflect.Resolution.Radius
