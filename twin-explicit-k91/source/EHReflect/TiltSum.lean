import EHReflect.TiltTest

/-! Sum all ranks before estimating the rough-tail cost. The tolerance is divided over finitely many ranks at fixed roughness. -/
noncomputable section
namespace EHReflect.Resolution.Tilt
open Filter Topology MeasureTheory Limit Four Arithmetic Path Finset Set Tower

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {a c : Pair → Parts} {ρ b A τ : ℝ} {n : ℕ}

theorem rankTimes (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hn : n < maxRank ρ) :
    rankFactor n * ρ ≤ 3 := by
  have h : rankFactor n ≤ (maxRank ρ:ℝ) := by
    rw [rankFactor]
    exact_mod_cast (show n+1 ≤ maxRank ρ from hn)
  have hu := h.trans (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 2/ρ)).le
  have hh := mul_le_mul_of_nonneg_right hu hρ.le
  rw [add_mul,div_mul_cancel₀ _ hρ.ne',one_mul] at hh
  linarith only [hh,hρ']

theorem rankWidth (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (h : b+τ ≤ ρ/200)
    (hn : n < maxRank ρ) : 50*(b+τ)*rankFactor n ≤ 1 := by
  have hr : 0 ≤ rankFactor n := by unfold rankFactor; positivity
  linarith only [rankTimes hρ hρ' hn,mul_le_mul_of_nonneg_left h hr]

theorem sumBlocks {r : Row β Pair} (hr : r.Pos) (hs : Holds r (fun w => |(a w).sum-1| ≤ 1/2))
    (ha : Facing a c) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (K : ℕ) :
    r.eval (moment ρ b a c K) ≤ ∑ n ∈ range (maxRank ρ), r.eval (block ρ b a c K n) := by
  unfold Row.eval
  rw [sum_comm (s:=range (maxRank ρ))]
  apply sum_le_sum
  intro j hj
  by_cases hw : r.w j = 0
  · simp only [hw,zero_mul,sum_const_zero,le_refl]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (moment_le ha hρ hρ' hb hb' K _ (hs j hj hw)) (hr j hj)

def total (A ρ b : ℝ) (K : ℕ) := A/b * (K*(1/(ρ/2))^K) + 1

theorem exponential (h : UpperRanks u R a c b τ A) (hs : unitRows u R a)
    (hp : ∀ᶠ i in (u : Filter ℕ), (R i).Pos) (ha : Facing a c)
    (hA : 0 ≤ A) (hb : 0 < b) (hb' : b ≤ 1) (hd : 0 < b+τ)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hw : b+τ ≤ ρ/200) (K : ℕ) :
    ∀ᶠ i in (u : Filter ℕ), (R i).eval (moment ρ b a c K) ≤ total A ρ b K := by
  let d := maxRank ρ
  let ε := 1/(d+1:ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have hx : (d:ℝ)*ε ≤ 1 := by
    rw [show (d:ℝ)*ε = d/(d+1:ℝ) by unfold ε; ring]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have he' : ∀ᶠ i in (u : Filter ℕ), ∀ n ∈ range d,
      (R i).eval (block ρ b a c K n) ≤ A/b * (rankTilt K n *
        natInt n (ρ/2) 1 (fun _ => 1)) + ε :=
    (eventually_all_finset _).mpr fun n hn =>
      estimateBlock h hs hA hb hd hρ hρ' (rankWidth hρ hρ' hw (mem_range.mp hn)) K ε he
  filter_upwards [hp,hs (1/2) (by norm_num),he'] with i hi hsi hei
  refine (sumBlocks hi hsi ha hρ hρ' hb hb' K).trans ((sum_le_sum hei).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have hu := mass_nat_bound (half_pos hρ) (by linarith only [hρ']) zero_le_one le_rfl K d
  rw [one_mul] at hu
  exact add_le_add (mul_le_mul_of_nonneg_left hu (div_nonneg hA hb.le)) hx

#print axioms exponential

end EHReflect.Resolution.Tilt
