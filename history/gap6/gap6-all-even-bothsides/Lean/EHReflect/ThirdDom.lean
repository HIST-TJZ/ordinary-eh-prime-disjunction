import EHReflect.TallThird
import EHReflect.BatchEstimate

/-! Transfer the rank-three tail to a two-prefix test, keeping the
small-prime square gain outside the normalized evaluation. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset

variable {X : ℕ} {b ρ : ℝ}

theorem Mode.count_mul (o : Mode) (D : Board) (c : ℝ) (F : ℕ → ℕ → ℝ) :
    o.count D (fun Y Z => c * F Y Z) = c * o.count D F := by
  simp only [count,mul_sum]
  apply sum_congr rfl
  intro n _
  ring

theorem thirdGate_bound : PrefixBound thirdGate 2 1 :=
  ⟨fun _ => by rw [thirdGate]; split <;> norm_num,zero_le_one,
    fun _ _ _ => by rw [thirdGate]; split <;> norm_num⟩

def thirdMajor (X : ℕ) (s : Bool) (b ρ : ℝ) :=
  (boost X ρ b baseSieve).income false thirdGate (1/64) (.direct s) X 2

theorem third_dominated (s : Bool) (hb : 0 < b) (hr : 0 < ρ) (hr' : ρ < 1)
    (hx : Real.log 3 / Real.log X < 1/4) :
    ((board X).front s).eval ((tiny ρ).indicator (third b)) ≤
      (6*(ρ/b)^2) * thirdMajor X s b ρ := by
  let o := Mode.direct s
  let f := fun x T => thirdGate x * shieldAt X (1/64) T
  let g := fun Z => boostAt X ρ b baseSieve Z
  have hm : thirdMajor X s b ρ =
      o.count (board X) (fun Y Z => prefixSum (Real.log X) 2 Y f * g Z) := by
    rw [← Mode.charge_right,thirdMajor,Batch.weighted_last]
    simp only [f,g,mul_assoc]
    rfl
  rw [Mode.count_third,hm,← Mode.count_mul,board_L]
  have ho : o.Allowed := trivial
  apply ho.count_mono
  intro Y Z hy hz
  have hp : 0 ≤ prefixSum (Real.log X) 2 Y f := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (digits_prod _ _).le
      (mul_nonneg (thirdGate_bound.nonneg _) (shield_nn _ _ _))
  have hn : 0 ≤ g Z := boost_nonneg _ _ _ _ _
  have hh : (if least (parts (Real.log X) Z) < ρ then
      sieve (Real.log X) (sieveProfile b) Z ^ 2 else 0) ≤ (ρ/b)^2 * g Z := by
    split
    · rename_i h
      exact boost_gain hz.log_pos hb hr hr' hz.residual h.le baseSieve
    · positivity
  have ht : 0 ≤ (if least (parts (Real.log X) Z) < ρ then
      sieve (Real.log X) (sieveProfile b) Z ^ 2 else 0) := by split <;> positivity
  have he : ranked (Real.log X) 3 Y List.prod ≤ 6 * prefixSum (Real.log X) 2 Y f :=
    tall_prefix hy hx
  exact (mul_le_mul he hh ht (by positivity)).trans_eq (by ring)

#print axioms third_dominated
end EHReflect.Arithmetic
