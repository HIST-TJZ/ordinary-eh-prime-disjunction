import EHReflect.GeometricRows
import EHReflect.BandPoint
import EHReflect.ThirdActual

/-! Finite linearity and the support of the bad two-column tail. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Four

theorem Mode.count_sum {α : Type*} (o : Mode) (D : Board) (s : Finset α) (F : α → ℕ → ℕ → ℝ) :
    o.count D (fun Y Z => ∑ i ∈ s, F i Y Z) = ∑ i ∈ s, o.count D (F i) := by
  simp only [Mode.count,mul_sum]
  rw [sum_comm]

theorem Mode.charge_sum {α : Type*} (o : Mode) (X k : ℕ) (s : Finset α) (F : α → Payoff) :
    o.charge X k (fun x T Z => ∑ i ∈ s, F i x T Z) = ∑ i ∈ s, o.charge X k (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charge,count,prefixSum]
  | @insert i s hi ih => simp only [sum_insert hi,charge_add,ih]

variable {X Y Z N J : ℕ} {r : ℝ}

def pairTail (X : ℕ) (ρ : ℝ) (F G : ℝ → ℝ) (Y Z : ℕ) :=
  if min (bottom X Y) (bottom X Z) < ρ then
    |weightAt X 1 F Y * weightAt X 1 G Z| else 0

theorem point_fringe (hr : BandRoom X r)
    (hc : ∀ T, ResidualInt X T → ∃ i ∈ range N, InScale X r T i)
    (hY : ResidualInt X Y) (hZ : ResidualInt X Z) (F G : ℝ → ℝ) (J : ℕ) :
    pairTail X (bandTop r J/4) F G Y Z ≤
      ∑ z ∈ fringe J N, dy z.1 * dy z.2 * pairedBand X r F G z.1 z.2 Y Z := by
  have hn (z : ℕ × ℕ) (_ : z ∈ fringe J N) :
      0 ≤ dy z.1 * dy z.2 * pairedBand X r F G z.1 z.2 Y Z :=
    mul_nonneg (mul_nonneg (dy_pos _).le (dy_pos _).le) (pairedBand_nn _ _ _ _ _ _ _ _)
  rw [pairTail]
  split
  · rename_i h
    obtain ⟨i,hi,hi'⟩ := hc Y hY
    obtain ⟨j,hj,hj'⟩ := hc Z hZ
    have hz : (i,j) ∈ fringe J N :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,
        (min_lt_iff.mp h).imp (hi'.small hr.pos) (hj'.small hr.pos)⟩
    exact (pairedBand_le hr hY hZ hi' hj' F G).trans (single_le_sum hn hz)
  · exact sum_nonneg hn

#print axioms point_fringe
end EHReflect.Arithmetic
