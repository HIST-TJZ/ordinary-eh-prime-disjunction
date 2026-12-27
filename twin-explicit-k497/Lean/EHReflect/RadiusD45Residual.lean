import EHReflect.RadiusCorrectionTriangle
import EHReflect.RadiusResidualTight
import EHReflect.RadiusCorrectionNTile
import EHReflect.Radius42Fee
import EHReflect.RadiusD45Energy

noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Weighted Separate

variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {x y : Pair → Parts} {ρ τ : ℝ} {F : ℝ → ℝ}

theorem rem45 (hf : Jet (Icc 0 1) 19 (2^272) F) :
    Jet (Icc 0 1) 1 (Four.dy 84) (Grid.remN fastD45 9 F) :=
  (remN_jet_triangle (by decide) (by decide) (by decide) hf).mono (subset_refl _) (by norm_num [fastD45,Four.dy,Grid.correctionTriangle,Grid.trianglePrice])

theorem residual45_cost (hρ : Down 2 ρ (-(61:ℤ))) :
    Sharp.allowance / (ρ/400) * (Four.dy 84)^2 ≤ 6800*(2:ℝ)^61*(Four.dy 84)^2 := by
  have h := ((upDy 61).le hρ (by norm_num))
  have hh : Four.dy 61/400 ≤ ρ/400 := div_le_div_of_nonneg_right h (by norm_num)
  have hp : 0 < Four.dy 61/400 := div_pos (Four.dy_pos _) (by norm_num)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left Sharp.allowNN hp hh) (sq_nonneg _)).trans ?_
  norm_num [Sharp.allowance,Four.dy]

theorem residual45_event (hρ : Down 2 ρ (-(61:ℤ))) (hρ' : ρ ≤ 1)
    (ht : UpperRanks v R x y (ρ/400) τ Sharp.allowance)
    (hs : unitRows v R x) (hp : ∀ᶠ i in (v : Filter ℕ), (R i).Pos) (ha : Facing x y)
    (hb : 0 < τ) (hu : τ ≤ ρ/400)
    (h : Jet (Icc 0 1) 1 (Four.dy 84) (Grid.remN fastD45 9 F)) :
    ∀ᶠ i in (v : Filter ℕ), (R i).eval
      (Speed.gain ρ (ρ/400) x y (rankSq (Grid.remN fastD45 9 F))) ≤ 6800*(2:ℝ)^61*(Four.dy 84)^2+Four.dy 100 := by
  have h₀ := hρ.pos
  have hv := Lattice.tolerance (g:=rankSq (Grid.remN fastD45 9 F)) ht hs hp ha Sharp.allowNN (by positivity)
    (by linarith only [hρ',h₀]) (by positivity) h₀ hρ' (by linarith only [hu])
    ((Q_cont h.cont).pow 2) (fun _ => sq_nonneg _) (Grid.remN_reference h (half_pos h₀) _)
    _ (Four.dy_pos 100)
  filter_upwards [hv] with i hi
  exact hi.trans (add_le_add (residual45_cost hρ) le_rfl)

#print axioms rem45
#print axioms residual45_event
end EHReflect.Resolution.Radius
