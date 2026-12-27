import EHReflect.K497Guard51
import EHReflect.K497WideReference
set_option linter.unusedVariables false

noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open Weighted Separate Radius Mirror
open scoped ContDiff
variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ→Row β Pair} {x y : Pair→Parts}
    {τ E W : ℝ} {F : ℝ→ℝ}

theorem guardCost (i n : ℕ) :
    Four.dy i / guard51 i n≤1+51*((n:ℝ)+1)*Four.dy i := by
  have hp := Four.dy_pos i
  unfold guard51
  rcases le_total (Four.dy i) (1/(51*((n:ℝ)+1))) with h|h
  · rw [min_eq_left h,div_self hp.ne']
    have hn : 0≤51*((n:ℝ)+1)*Four.dy i := by positivity
    linarith
  · rw [min_eq_right h,div_div_eq_mul_div,div_one]
    nlinarith

theorem referenceBound (hf : Regular F) (hE : EHReflect.energy 1 (deriv F)≤E) :
    (∑ n∈range 168,natInt n (gap/2) 1 (rankSq F))≤E := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hf.smooth
  exact (refSq_bound (half_pos gap_pos) zero_lt_one le_rfl hf.cost.profile
    (fun x=>(hd x).hasDerivAt) hc.continuous _).trans hE

theorem layerBound (i : ℕ) (e : ℝ) (he : 0≤e) (hf : Regular F)
    (hE : EHReflect.energy 1 (deriv F)≤E) (hW : rankedRef 168 (gap/2) 1 F≤W) :
    Four.dy i*(∑ n∈range 168,
      (Sharp.allowance/guard51 i n*natInt n (gap/2) 1 (rankSq F)+e))≤
      17*E+17*51*Four.dy i*W+168*e*Four.dy i := by
  have hh := referenceBound hf hE
  have hp := Four.dy_pos i
  have hs (n : ℕ) : 0≤natInt n (gap/2) 1 (rankSq F) :=
    natInt_pos (half_pos gap_pos) n 1 (fun _=>sq_nonneg _)
  rw [mul_sum]
  have hsum : (∑ n∈range 168,
      Four.dy i*(Sharp.allowance/guard51 i n*natInt n (gap/2) 1 (rankSq F)+e))≤
      ∑ n∈range 168,
        (17*natInt n (gap/2) 1 (rankSq F)+17*51*Four.dy i*((n:ℝ)+1)*natInt n (gap/2) 1 (rankSq F)+Four.dy i*e) := by
    apply sum_le_sum
    intro n hn
    have h := mul_le_mul_of_nonneg_right (guardCost i n) (mul_nonneg (by norm_num : (0:ℝ)≤17) (hs n))
    unfold Sharp.allowance
    convert (add_le_add_right h (Four.dy i*e)) using 1 <;> ring
  refine hsum.trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have hw : ∑ n∈range 168, (17*51*Four.dy i*((n:ℝ)+1))*natInt n (gap/2) 1 (rankSq F)
      = 17*51*Four.dy i*rankedRef 168 (gap/2) 1 F := by
    unfold rankedRef
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    push_cast
    ring
  rw [hw]
  have hp1 := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤17)
  have hp2 := mul_le_mul_of_nonneg_left hW (show 0≤17*51*Four.dy i by positivity)
  linarith only [hp1,hp2]

theorem partner_event (hf : Regular F) (hE : EHReflect.energy 1 (deriv F)≤E)
    (hW : rankedRef 168 (gap/2) 1 F≤W)
    (hs : unitRows v R x) (hp : ∀ᶠ j in (v:Filter ℕ),(R j).Pos)
    (ha : Facing x y) (hτ : 0<τ) (hrough : τ≤Four.dy 36/400)
    (ht : ∀ i∈range 37,∀ n∈range 168, UpperRanks v R x y (guard51 i n) τ Sharp.allowance) :
    ∀ᶠ j in (v:Filter ℕ),(R j).eval (partner gap 168 x y F)≤17*(37*E+51*W)+1 := by
  let eps : ℝ := 1/168
  have he : 0<eps := by unfold eps;positivity
  have hs' : τ≤Four.dy 12/400 :=
    hrough.trans (div_le_div_of_nonneg_right (dy_antitone (by decide : 12≤36)) (by norm_num))
  have hf' : ∀ᶠ j in (v:Filter ℕ),∀ i∈range 37,∀ n∈range 168,
      (R j).eval (Speed.piece gap (guard51 i n) x y (rankSq F) n)≤
      Sharp.allowance/guard51 i n*natInt n (gap/2) 1 (rankSq F)+eps := by
    apply (eventually_all_finset _).mpr
    intro i hi
    apply (eventually_all_finset _).mpr
    intro n hn
    have hu := hrough.trans (guard51_lower (by decide : 12≤36)
      (Nat.lt_succ_iff.mp (mem_range.mp hi)) (show n<512 from (mem_range.mp hn).trans (by decide)))
    exact Speed.testOne (ht i hi n hn) hs Sharp.allowNN (guard51_pos _ _)
      (add_pos (guard51_pos _ _) hτ) gap_pos gap_lt.le
      (guard51_width (show n<512 from (mem_range.mp hn).trans (by decide)) hτ hs')
      ((Q_cont hf.smooth.continuous).pow 2) (fun _=>sq_nonneg _) eps he
  filter_upwards [hp,hs (1/2) (by norm_num),hf'] with j hj hj' hh
  have hlayer (i : ℕ) (hi : i∈range 37) :
      Four.dy i*(∑ n∈range 168,(R j).eval (Speed.piece gap (guard51 i n) x y (rankSq F) n))≤
          17*E+17*51*Four.dy i*W+168*eps*Four.dy i :=
    (mul_le_mul_of_nonneg_left (sum_le_sum (hh i hi)) (Four.dy_pos i).le).trans
      (layerBound i eps he.le hf hE hW)
  have h0 := layer_rank_row51 hj ha gap_down gap_lt.le (by decide : 1≤36) 168 F hj'
  refine h0.trans ((add_le_add (hlayer 36 (by decide))
    (sum_le_sum fun i hi=>hlayer i (mem_range.mpr (mem_Ico.mp hi).2))).trans ?_)
  unfold eps
  simp only [sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,← sum_mul,← mul_sum]
  norm_num [Finset.sum_Ico_succ_top,Four.dy]
  ring_nf
  linarith

#print axioms partner_event
end EHReflect.Resolution.K497
