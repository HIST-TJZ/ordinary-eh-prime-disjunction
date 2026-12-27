import EHReflect.PrimeSets

/-! Fully quantitative calibration of the normalized one-sieve kernel,
and a scale-uniform bound allowing the omission of marked primes. -/
noncomputable section
namespace EHReflect.Short
open Finset

variable {X w k : ℕ} {U : Finset ℕ} {B x v : ℝ} {F : ℝ → ℝ}

theorem Window.single_error (h : Window X w) (hF : Ends F) (hc : SmoothCost (k+6) B F)
    (hx : 0 ≤ x) :
    |Real.log X / D X w * raw (Real.log X) (large X w) F x + deriv F x| ≤
      70*B*Real.log w / Real.log X := by
  have hn := h.D_pos
  have hp := h.log_pos
  have hb := hc.nn
  have h₀ := h.lower.trans (Real.log_le_log h.pos (show (w:ℝ) ≤ X by exact_mod_cast h.le))
  have h₁ := raw_main h₀ le_rfl (prime_large X w) hF hc hx
  have h₂ := mass_main (prime_below w) hp hx hc.down
    (X:=X) (R:=large X w) fun _ he => avoid_large he
  have h₃ := cost_below w
  change _ ≤ 66*B*D X w at h₁
  change |harm _ _ _ _ _ - D X w * _| ≤ B/_ * (D X w * _) at h₂
  let Z := raw (Real.log X) (large X w) F x
  let M := harm (Real.log X) X (large X w) (deriv F) x
  have he : Real.log X / D X w * Z + deriv F x =
      ((Real.log X*Z+M) - (M-D X w*deriv F x))/D X w := by field_simp; ring
  rw [he,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  refine (abs_sub _ _).trans ((add_le_add ((le_div_iff₀' hp).mpr h₁) h₂).trans ?_)
  have hl := mul_le_mul_of_nonneg_left (add_le_add
    (show (66:ℝ) ≤ 66*Real.log w by linarith [h.lower]) h₃)
    (show 0 ≤ B*D X w / Real.log X by positivity)
  convert hl using 1 <;> ring

theorem Window.marked_bound (h : Window X w) (hu : U ⊆ large X w)
    (hl : Real.log (val U) ≤ Real.log X) (hv : 1 ≤ v) (hv' : v ≤ Real.log X)
    (hF : Ends F) (hc : SmoothCost (k+4) B F) (hx : 0 ≤ x) :
    v * |raw v (large X w \ U) F x| ≤ 484*B*Real.log w := by
  have hp : Primes (large X w \ U) := fun p e => prime_large _ _ p (mem_sdiff.mp e).1
  have hb := hc.nn
  apply (raw_uniform hv hv' hp hF hc hx).trans
  exact (mul_le_mul_of_nonneg_left (h.mass_extra hu hl) (by positivity : 0 ≤ 22*B)).trans
    (le_of_eq (by ring))

#print axioms Window.single_error
#print axioms Window.marked_bound
end EHReflect.Short
