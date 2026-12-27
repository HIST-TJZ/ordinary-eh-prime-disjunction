import EHReflect.RadiusLocal
import EHReflect.RadiusGuard

/-! The other square is multiplied by the opposing minimum. Summing over its dyadic position costs only a single constant. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate Opposite

variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {x y : Pair → Parts} {ρ τ : ℝ} {L r i : ℕ} {F : ℝ → ℝ}

theorem local_control (h : Regular F) (ht : UpperRanks v R x y (guard i) τ Sharp.allowance)
    (hs : unitRows v R x) (hp : ∀ᶠ j in (v : Filter ℕ), (R j).Pos)
    (ha : Facing x y) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hτ : 0 < τ) (hu : τ ≤ guard i)
    (hr : r ≤ 1024) :
    ∀ᶠ j in (v : Filter ℕ), (R j).eval (localGain ρ (guard i) r x y (rankSq F)) ≤ unitPrice i := by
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
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,unitPrice]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.reference (half_pos hρ) r)
    (div_nonneg Sharp.allowNN hg.le)) hx

def partner (ρ : ℝ) (r : ℕ) (x y : Pair → Parts) (F : ℝ → ℝ) :=
  {z | ρ ≤ Limit.inner z ∧ (x z).length ≤ r}.indicator (fun z => least (y z)*rankSq F (x z))

theorem partner_nn (ha : Facing x y) (hρ : 0 < ρ) (r : ℕ) (F : ℝ → ℝ) (z : Pair) :
    0 ≤ partner ρ r x y F z := by
  refine indicator_nonneg (s:={z | ρ ≤ Limit.inner z ∧ (x z).length ≤ r}) ?_ _
  exact fun w hw => mul_nonneg (hρ.le.trans (hw.1.trans (ha w).2.2)) (sq_nonneg _)

theorem partner_le (ha : Facing x y) (hρ : Down 2 ρ (-L)) (r : ℕ) (F : ℝ → ℝ) (z : Pair) :
    partner ρ r x y F z ≤ ∑ i ∈ range (L+1),
      2*Four.dy i * localGain ρ (guard i) r x y (rankSq F) z := by
  have hn (i : ℕ) (_ : i ∈ range (L+1)) :
      0 ≤ 2*Four.dy i * localGain ρ (guard i) r x y (rankSq F) z :=
    mul_nonneg (mul_nonneg (by norm_num) (Four.dy_pos i).le)
      (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  by_cases hz : z ∈ {z | ρ ≤ Limit.inner z ∧ (x z).length ≤ r}
  · obtain ⟨i,hi,h₁,h₂⟩ := bandIndex (((upDy L).le hρ le_rfl).trans
      (hz.1.trans (ha z).2.2)) (least_one _)
    have hh : z ∈ {w | (x w).length ≤ r ∧ ρ ≤ least (x w) ∧ guard i ≤ least (y w)} :=
      ⟨hz.2,hz.1.trans (ha z).2.1,(guard_dy i).trans h₁⟩
    refine le_trans ?_ (single_le_sum hn (mem_range.mpr (Nat.lt_succ_of_le hi)))
    rw [partner,indicator_of_mem hz,localGain,indicator_of_mem hh]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
  rw [partner,indicator_of_not_mem hz]
  exact sum_nonneg hn

#print axioms local_control
#print axioms partner_nn
#print axioms partner_le

end EHReflect.Resolution.Radius
