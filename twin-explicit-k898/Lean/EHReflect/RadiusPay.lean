import EHReflect.RadiusPartner
import EHReflect.RadiusResidual

/-! Sum the ordinary projected squares only through the actual rank cutoff. The finite set of guards is fixed before passage to the limit. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {x y : Pair → Parts} {ρ τ : ℝ} {L r m z I G q a j : ℕ} {F : ℝ → ℝ}

theorem partner_row {S : Row β Pair} (hp : S.Pos) (ha : Facing x y)
    (hρ : Down 2 ρ (-L)) (r : ℕ) (F : ℝ → ℝ) :
    S.eval (partner ρ r x y F) ≤ ∑ i ∈ range (L+1),
      2*Four.dy i * S.eval (localGain ρ (guard i) r x y (rankSq F)) := by
  unfold Row.eval
  simp_rw [mul_sum]
  rw [sum_comm (s:=range (L+1))]
  apply sum_le_sum
  intro k hk
  simp_rw [mul_left_comm (2*Four.dy _) (S.w k),← mul_sum]
  exact mul_le_mul_of_nonneg_left (partner_le ha hρ r F (S.point k)) (hp k hk)

theorem Mesh.partner_control (h : Mesh m z I G q L r a j) (hf : Regular F)
    (hs : unitRows v R x) (hp : ∀ᶠ k in (v : Filter ℕ), (R k).Pos)
    (ha : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (ht : ∀ i ∈ range (L+1), UpperRanks v R x y (guard i) (2*band (2^z)) Sharp.allowance) :
    ∀ᶠ k in (v : Filter ℕ), multiplier⁻¹ * (R k).eval (partner ρ r x y F) ≤ 1/16 := by
  have hr : r ≤ 1024 :=
    h.bits.trans ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h.cap).trans (by decide))
  have h₁ := roughBand (downDy L) h.rough
  have h₂ : ∀ᶠ k in (v : Filter ℕ), ∀ i ∈ range (L+1),
      (R k).eval (localGain ρ (guard i) r x y (rankSq F)) ≤ unitPrice i :=
    (eventually_all_finset _).mpr fun i hi =>
      local_control hf (ht i hi) hs hp ha hρ.pos hρ'
        (mul_pos (by norm_num) (band_pos (pairGe h.window)))
        (h₁.trans (guard_lower h.samples (Nat.lt_succ_iff.mp (mem_range.mp hi)))) hr
  filter_upwards [hp,h₂] with k hk hh
  have hc := (partner_row hk ha hρ r F).trans ((sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (hh i hi) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (Four.dy_pos i).le))).trans (guard_total h.low))
  exact (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr positive.le)).trans
    (by norm_num [multiplier])

#print axioms partner_row
#print axioms Mesh.partner_control

end EHReflect.Resolution.Radius
