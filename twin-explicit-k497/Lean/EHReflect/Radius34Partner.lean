import EHReflect.RadiusTightReference
import EHReflect.RadiusGuardDirect
import EHReflect.Radius39Partner
import EHReflect.RadiusPartner

noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Weighted Separate Opposite
variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {x y : Pair → Parts} {ρ τ : ℝ} {L r i : ℕ} {F : ℝ → ℝ}

def unitPriceTightDirect (i : ℕ) := Sharp.allowance/guardDirect i*(3/4) + 1

theorem guard_costTightDirect (i : ℕ) :
    Four.dy i * unitPriceTightDirect i ≤ (51/4)*(1+28000*Four.dy i)+Four.dy i := by
  have hp := Four.dy_pos i
  have he : Four.dy i / min (Four.dy i) (1/28000) ≤ 1+28000*Four.dy i := by
    rcases le_total (Four.dy i) (1/28000) with h|h
    · rw [min_eq_left h,div_self hp.ne'];linarith
    · rw [min_eq_right h];linarith
  unfold unitPriceTightDirect Sharp.allowance guardDirect
  refine le_trans (le_of_eq ?_) (show
    (51/4)*(Four.dy i / min (Four.dy i) (1/28000))+Four.dy i ≤
      (51/4)*(1+28000*Four.dy i)+Four.dy i from by linarith only [he])
  ring

theorem local_controlTightDirect (h : Regular F) (hE : EHReflect.energy 1 (deriv F) ≤ 3/4) (ht : UpperRanks v R x y (guardDirect i) τ Sharp.allowance)
    (hs : unitRows v R x) (hp : ∀ᶠ j in (v : Filter ℕ), (R j).Pos)
    (ha : Facing x y) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hτ : 0 < τ) (hu : τ ≤ guardDirect i)
    (hr : r ≤ 512) (hsmall : τ≤Four.dy 10/400) :
    ∀ᶠ j in (v : Filter ℕ), (R j).eval (localGain ρ (guardDirect i) r x y (rankSq F)) ≤ unitPriceTightDirect i := by
  let ε := 1/((r:ℝ)+1)
  have he : 0 < ε := by unfold ε;positivity
  have hx : (r:ℝ)*ε ≤ 1 := by
    rw [show (r:ℝ)*ε = r/(r+1:ℝ) by unfold ε;ring]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hg := guardDirect_pos i
  have ht' : ∀ᶠ j in (v : Filter ℕ), ∀ n ∈ range r,
      (R j).eval (Speed.piece ρ (guardDirect i) x y (rankSq F) n) ≤
        Sharp.allowance/guardDirect i * natInt n (ρ/2) 1 (rankSq F) + ε :=
    (eventually_all_finset _).mpr fun n hn =>
      Speed.testOne ht hs Sharp.allowNN hg (add_pos hg hτ) hρ hρ'
        (guardDirect_width hu hτ hr hsmall (mem_range.mp hn)) ((Q_cont h.smooth.continuous).pow 2)
        (fun _ => sq_nonneg _) ε he
  filter_upwards [hp,hs (1/2) (by norm_num),ht'] with j hj hsj h₁
  refine (local_sum (g:=rankSq F) r hj hsj ha hρ hρ' hg ((guardDirect_le i).trans (by norm_num))
    (fun _ => sq_nonneg _)).trans ((sum_le_sum h₁).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,unitPriceTightDirect]
  exact add_le_add (mul_le_mul_of_nonneg_left (referenceTight h hE (half_pos hρ) r)
    (div_nonneg Sharp.allowNN hg.le)) hx


#print axioms guard_costTightDirect
#print axioms local_controlTightDirect
end EHReflect.Resolution.Radius
