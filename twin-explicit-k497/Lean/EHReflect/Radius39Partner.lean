import EHReflect.RadiusTightReference
import EHReflect.RadiusLayerCake
import EHReflect.RadiusPartner

noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Weighted Separate Opposite
variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {x y : Pair → Parts} {ρ τ : ℝ} {L r i : ℕ} {F : ℝ → ℝ}

def unitPriceTight (i : ℕ) := Sharp.allowance/guard i*(3/4) + 1

theorem referenceTight {F : ℝ → ℝ} (h : Regular F) (he : EHReflect.energy 1 (deriv F) ≤ 3/4)
    {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∑ i ∈ range n, natInt i b 1 (rankSq F)) ≤ 3/4 := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp h.smooth
  exact (refSq_bound hb zero_lt_one le_rfl h.cost.profile (fun x => (hd x).hasDerivAt)
    hc.continuous n).trans he

theorem guard_costTight (i : ℕ) :
    Four.dy i * unitPriceTight i ≤ 5101 * (1+1024*Four.dy i) := by
  have hp := Four.dy_pos i
  have he : Four.dy i / min (Four.dy i) (1/1024) ≤ 1+1024*Four.dy i := by
    rcases le_total (Four.dy i) (1/1024) with h|h
    · rw [min_eq_left h,div_self hp.ne'];linarith
    · rw [min_eq_right h];linarith
  unfold unitPriceTight Sharp.allowance guard
  rw [div_div_eq_mul_div]
  refine le_trans (le_of_eq ?_) (show
    5100*(Four.dy i / min (Four.dy i) (1/1024))+Four.dy i ≤
      5101*(1+1024*Four.dy i) from by linarith only [he,hp])
  ring

theorem local_controlTight (h : Regular F) (hE : EHReflect.energy 1 (deriv F) ≤ 3/4) (ht : UpperRanks v R x y (guard i) τ Sharp.allowance)
    (hs : unitRows v R x) (hp : ∀ᶠ j in (v : Filter ℕ), (R j).Pos)
    (ha : Facing x y) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hτ : 0 < τ) (hu : τ ≤ guard i)
    (hr : r ≤ 1024) :
    ∀ᶠ j in (v : Filter ℕ), (R j).eval (localGain ρ (guard i) r x y (rankSq F)) ≤ unitPriceTight i := by
  let ε := 1/((r:ℝ)+1)
  have he : 0 < ε := by unfold ε;positivity
  have hx : (r:ℝ)*ε ≤ 1 := by
    rw [show (r:ℝ)*ε = r/(r+1:ℝ) by unfold ε;ring]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hg := guard_pos i
  have ht' : ∀ᶠ j in (v : Filter ℕ), ∀ n ∈ range r,
      (R j).eval (Speed.piece ρ (guard i) x y (rankSq F) n) ≤
        Sharp.allowance/guard i * natInt n (ρ/2) 1 (rankSq F) + ε :=
    (eventually_all_finset _).mpr fun n hn =>
      Speed.testOne ht hs Sharp.allowNN hg (add_pos hg hτ) hρ hρ'
        (guard_width hu hτ hr (mem_range.mp hn)) ((Q_cont h.smooth.continuous).pow 2)
        (fun _ => sq_nonneg _) ε he
  filter_upwards [hp,hs (1/2) (by norm_num),ht'] with j hj hsj h₁
  refine (local_sum (g:=rankSq F) r hj hsj ha hρ hρ' hg ((guard_le i).trans (by norm_num))
    (fun _ => sq_nonneg _)).trans ((sum_le_sum h₁).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,unitPriceTight]
  exact add_le_add (mul_le_mul_of_nonneg_left (referenceTight h hE (half_pos hρ) r)
    (div_nonneg Sharp.allowNN hg.le)) hx


#print axioms guard_costTight
#print axioms local_controlTight
end EHReflect.Resolution.Radius
