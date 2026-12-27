import EHReflect.PowerComparison
import EHReflect.PowerLimit

/-! Move the completed polynomial to y only after comparing its value
with the exact low-rank weight on every residual. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments

def truePower (X j : ℕ) (b : ℝ) (g : Parts → ℝ) : Payoff :=
  fun x T Z => g (topUp x) * (completed (Real.log X) j T * shieldAt X b Z)

def idealPower (X j : ℕ) (b : ℝ) (g : Parts → ℝ) : Payoff :=
  fun x T Z => g (topUp x) *
    (sieve (Real.log X) (complete j (1-x.sum)) T * shieldAt X b Z)

def drift (h : ℝ) (X : ℕ) := 6 * ((Real.log 3 / Real.log X)/h)

variable {o : Mode} {b D h : ℝ} {X T k j : ℕ} {x : Parts} {g : Parts → ℝ}

theorem moment_true (o : Mode) (X k j : ℕ) (b : ℝ) (g : Parts → ℝ) :
    o.moment (board X) b k j g = o.charge X k (truePower X j b g) := by
  rw [Mode.moment,board_L,← Mode.charge_right]
  simp only [truePower,mul_assoc]
  rfl

theorem drift_nn (hh : 0 < h) (X : ℕ) : 0 ≤ drift h X :=
  mul_nonneg (by norm_num)
    (div_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_natCast_nonneg X)) hh.le)

theorem drift_limit (h : ℝ) : Tendsto (drift h) atTop (𝓝 0) := by
  simpa only [drift,zero_div,mul_zero] using (log_gap_zero.div_const h).const_mul 6

theorem compare_point (hj : j = 2 ∨ j = 3) (hl : 0 < Real.log X) (hh : 0 < h)
    (hg : Real.log 3 / Real.log X ≤ h) (hs : 50*h < 1-x.sum)
    (ht : PrefixRoom X k x T) (hT : ResidualInt X T) :
    Clamped (drift h X) (completed (Real.log X) j T)
      (sieve (Real.log X) (complete j (1-x.sum)) T) := by
  let l := parts (Real.log X) T
  let a := (Real.log 3 / Real.log X)/h
  let e := 1-x.sum-l.sum
  have he : l.sum = part (Real.log X) T := parts_sum _ hT.sq
  have hp : posList l := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact (coord_range hl (hT.primes_mem (Finset.mem_toList.mp hp))).1
  have ha : 0 ≤ a := div_nonneg
    (div_nonneg (Real.log_nonneg (by norm_num)) hl.le) hh.le
  have h₁ : 0 ≤ e := sub_nonneg.mpr (by rw [he]; exact ht.lower)
  have h₂ : e ≤ Real.log 3 / Real.log X := by unfold e; rw [he]; exact ht.gap
  have h₃ : h ≤ l.sum := by unfold e at h₂; linarith
  have h₄ : e ≤ a*l.sum :=
    h₂.trans ((div_mul_cancel₀ _ hh.ne').ge.trans (mul_le_mul_of_nonneg_left h₃ ha))
  have h₅ := hh.trans_le h₃
  have h₆ := h₂.trans (hg.trans h₃)
  change Clamped (6*a) (Q (complete j (part (Real.log X) T)) l)
    (Q (complete j (1-x.sum)) l)
  rw [← he,show 1-x.sum = l.sum+e by unfold e; ring]
  rcases hj with rfl|rfl
  · exact comparison_quad hp ha h₁ h₄ h₅
  · exact comparison_cube hp ha h₁ h₄ h₅ h₆

theorem Clamped.scale {a p q c d : ℝ} (h : Clamped a p q) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Clamped a (c * (p*d)) (c * (q*d)) :=
  ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.1 hd) hc,
   (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.2 hd) hc).trans_eq (by ring)⟩

#print axioms compare_point
end EHReflect.Arithmetic
