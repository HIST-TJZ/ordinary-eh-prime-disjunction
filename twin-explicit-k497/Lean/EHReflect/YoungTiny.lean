import EHReflect.YoungGate

/-! The small opposing factor has quadratic cost even without a second product on the rank-three column. -/
noncomputable section
namespace EHReflect.Resolution.Quadratic
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Opposite 

variable {X : ℕ} {b ρ : ℝ}

theorem count_wide (D : Board) (s : Bool) (b ρ : ℝ) :
    (D.front s).eval ((tiny ρ).indicator (Opposite.wide b)) =
      (Mode.direct s).count D fun Y Z => ranked D.L 3 Y (fun _ => 1) *
        (if least (parts D.L Z) < ρ then sieve D.L (sieveProfile b) Z ^ 2 else 0) := by
  let g := fun z : Parts => if least z < ρ then square b z else 0
  have he : (tiny ρ).indicator (Opposite.wide b) =
      fun w => selectRank 3 (fun _ => 1) g (first w) (last w) := by
    funext w
    by_cases hh : least (last w) < ρ
    · rw [Set.indicator_of_mem (show w ∈ tiny ρ from hh)]
      simp only [Opposite.wide,marked,selectRank,g,hh,if_true,Nat.reduceAdd]
    · rw [Set.indicator_of_not_mem (show w ∉ tiny ρ from hh)]
      simp only [selectRank,g,if_neg hh,mul_zero,ite_self]
  rw [he]
  apply Mode.count_rank (o:=Mode.direct s) trivial D 3 (fun _ => 1) g
  intro x z h
  simp only [g,least_perm h,square_perm h]

theorem wide_dominated (s : Bool) (hb : 0 < b) (hr : 0 < ρ) (hr' : ρ < 1)
    (hx : Real.log 3 / Real.log X < 1/4) :
    ((board X).front s).eval ((tiny ρ).indicator (Opposite.wide b)) ≤
      (6*(ρ/b)^2) * thirdMajor X s b ρ := by
  let o := Mode.direct s
  let f := fun x T => thirdGate x * shieldAt X (1/64) T
  let g := fun Z => boostAt X ρ b baseSieve Z
  have hm : thirdMajor X s b ρ =
      o.count (board X) (fun Y Z => prefixSum (Real.log X) 2 Y f * g Z) := by
    rw [← Mode.charge_right,thirdMajor,Batch.weighted_last]
    simp only [f,g,mul_assoc]
    rfl
  rw [count_wide,hm,← Mode.count_mul,board_L]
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
  have he : ranked (Real.log X) 3 Y (fun _ => 1) ≤ 6 * prefixSum (Real.log X) 2 Y f :=
    wide_prefix hy hx
  exact (mul_le_mul he hh ht (by positivity)).trans_eq (by ring)


#print axioms count_wide
#print axioms wide_dominated

end EHReflect.Resolution.Quadratic
