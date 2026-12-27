import EHReflect.RadiusBoundaryNorm

noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Short SizedLimit
variable {X Y Z N i j J : ℕ} {r u : ℝ}

theorem balanceHalf {x y a c P Q : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hx : x^2 ≤ a^4 * P) (hy : y^2 ≤ c^4 * Q) :
    |x*y| ≤ a*c*((u*(c^2*P) + u⁻¹*(a^2*Q))/2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow (a*c)]
  refine (mul_le_mul hx hy (sq_nonneg _) (by positivity)).trans ?_
  rw [show a^4*P*(c^4*Q) = (a*c)^2*(u*(c^2*P)*(u⁻¹*(a^2*Q))) by field_simp;ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [sq_nonneg (u*(c^2*P)-u⁻¹*(a^2*Q))]

theorem major_leHalf (hu : 0 < u) (hr : BandRoom X r) (hY : ResidualInt X Y)
    (hZ : ResidualInt X Z) (hi : InScale X r Y i) (hj : InScale X r Z j)
    (h : 0 < i ∨ 0 < j) (F G : ℝ → ℝ) :
    |weightAt X 1 F Y * weightAt X 1 G Z| ≤ dy i * dy j * (major X r u F G i j Y Z/2) := by
  unfold major
  split
  · rename_i he
    have hp := small_square hr hZ hj (h.resolve_left (by omega)) G
    have hl := balanceHalf hu (dy_pos j).le (dy_pos i).le
      (mul_nonneg (sq_nonneg _) (Arithmetic.energy_nn _ _ _ _ _ _)) (Marked.energy_nn _ _ _ _ _)
      hp (Marked.square hi hr hY F)
    simp only [arm,pairHalf,Marked.halfBand,Bool.not_false,Bool.false_eq_true,if_true,if_false,
      roughAt,hi.rough hr hY,hj.rough hr hZ,mul_one,one_mul]
    rw [mul_comm (weightAt _ _ _ _),mul_comm (dy i)]
    convert hl using 1
    ring
  · rename_i he
    have hp := small_square hr hY hi (Nat.pos_of_ne_zero he) F
    have hl := balanceHalf hu (dy_pos i).le (dy_pos j).le
      (mul_nonneg (sq_nonneg _) (Arithmetic.energy_nn _ _ _ _ _ _)) (Marked.energy_nn _ _ _ _ _)
      hp (Marked.square hj hr hZ G)
    simp only [arm,pairHalf,Marked.halfBand,Bool.not_true,Bool.false_eq_true,if_true,if_false,
      roughAt,hi.rough hr hY,hj.rough hr hZ,mul_one,one_mul]
    convert hl using 1
    ring

theorem onFringeHalf (hu : 0 < u) (hr : BandRoom X r)
    (hc : ∀ T, ResidualInt X T → ∃ i ∈ range N, InScale X r T i)
    (hY : ResidualInt X Y) (hZ : ResidualInt X Z) (F G : ℝ → ℝ) (hJ : 0 < J) :
    pairTail X (bandTop r J/4) F G Y Z ≤
      ∑ z ∈ fringe J N, dy z.1 * dy z.2 * (major X r u F G z.1 z.2 Y Z/2) := by
  have hn (z : ℕ × ℕ) (_ : z ∈ fringe J N) :
      0 ≤ dy z.1 * dy z.2 * (major X r u F G z.1 z.2 Y Z/2) := by
    apply mul_nonneg (mul_nonneg (dy_pos _).le (dy_pos _).le)
    apply div_nonneg _ (by norm_num)
    unfold major
    split <;> exact arm_nn hu _ _ _ _ _ _ _ _ _
  rw [pairTail]
  split
  · rename_i h
    obtain ⟨i,hi,hi'⟩ := hc Y hY
    obtain ⟨j,hj,hj'⟩ := hc Z hZ
    have ht := (min_lt_iff.mp h).imp (hi'.small hr.pos) (hj'.small hr.pos)
    have hz : (i,j) ∈ fringe J N := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ht⟩
    exact (major_leHalf hu hr hY hZ hi' hj' (by omega) F G).trans (single_le_sum hn hz)
  · exact sum_nonneg hn


#print axioms major_leHalf
#print axioms onFringeHalf
end EHReflect.Resolution.Localize
