import EHReflect.WeightProfile

/-! The unconditioned column contributes its reference energy, uniformly in the two profile scales. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Four

variable {F : ℝ → ℝ}

theorem Regular.energy (h : Regular F) : EHReflect.energy 1 (deriv F) ≤ 64 := by
  have hc := (contDiff_infty_iff_deriv.mp h.smooth).2.continuous
  unfold EHReflect.energy
  refine (intervalIntegral.integral_mono_on (g:=fun _ => (64:ℝ)) zero_le_one
    ((hc.pow 2).intervalIntegrable 0 1) (intervalIntegral.intervalIntegrable_const _) ?_).trans
      (by norm_num)
  intro x _
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h.slope x) 2
  rw [sq_abs] at hh
  exact hh.trans_eq (by norm_num)

theorem Regular.reference (h : Regular F) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∑ i ∈ range n, natInt i b 1 (rankSq F)) ≤ 64 := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp h.smooth
  exact (refSq_bound hb zero_lt_one le_rfl h.cost.profile (fun x => (hd x).hasDerivAt)
    hc.continuous n).trans h.energy

variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {a c : Pair → Parts} {ρ τ : ℝ} {L : ℕ}

def price (L : ℕ) := (2:ℝ)^(L+25)

theorem price_pos (L : ℕ) : 0 < price L := by unfold price;positivity

theorem smallPrice (h : Down 2 ρ (-L)) :
    (price L)⁻¹ * (Sharp.allowance / (ρ/400) * 64 + 1) ≤ 1/16 := by
  have h₁ := h.div (up2 400 9 (by norm_num) (by norm_num)) (by norm_num)
  have h₂ := (up2 Sharp.allowance 5 Sharp.allowNN (by norm_num [Sharp.allowance])).div h₁
  have h₃ := (h₂.mul (up2 64 6 (by norm_num) (by norm_num))).add (upOne le_rfl)
  have hh := (down2Pow (L+25)).inv.mul h₃
  exact (hh.raise (b:=-4) (by omega)).hi.trans (by norm_num)

theorem Regular.control (h : Regular F) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (ht : UpperRanks v R a c (ρ/400) τ Sharp.allowance)
    (hs : unitRows v R a) (hp : ∀ᶠ i in (v : Filter ℕ), (R i).Pos) (ha : Facing a c)
    (hb : 0 < τ) (hu : τ ≤ ρ/400) :
    ∀ᶠ i in (v : Filter ℕ),
      (price L)⁻¹ * (R i).eval (Speed.gain ρ (ρ/400) a c (rankSq F)) ≤ 1/16 := by
  have h₀ := hρ.pos
  have he := Speed.control (g:=rankSq F) ht hs hp ha Sharp.allowNN (by positivity)
    (by linarith only [hρ',h₀]) (by positivity) h₀ hρ' (by linarith only [hu])
    ((Q_cont h.smooth.continuous).pow 2) (fun _ => sq_nonneg _) (h.reference (half_pos h₀) _)
  filter_upwards [he] with i hi
  exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (price_pos L).le)).trans (smallPrice hρ)

#print axioms Regular.energy
#print axioms Regular.reference
#print axioms smallPrice
#print axioms Regular.control
end EHReflect.Resolution.Weighted
