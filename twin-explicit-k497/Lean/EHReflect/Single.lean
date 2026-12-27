import EHReflect.Quadrature

/-! Iterating the bounded discrepancy three times. No asymptotic
hypothesis on harmonic sums or Möbius cancellation is used. -/
noncomputable section
namespace EHReflect.Short
open Finset

variable {v B x : ℝ} {P : Finset ℕ} {X k : ℕ} {F : ℝ → ℝ}

theorem raw_rem (hv : 1 ≤ v) (hX : v ≤ Real.log X) (hp : Primes P)
    (hF : Ends F) (h : SmoothCost (k+1) B F) (hx : 0 ≤ x) :
    raw v P (rem v X F) x = harm v X P (deriv F) x + v * raw v P F x := by
  exact (raw_eq v P X F (deriv F) x).trans (congrArg (· + v * raw v P F x)
    (inverse hp (zero_lt_one.trans_le hv) hX (hF.down h) hx))

theorem raw_step (hv : 1 ≤ v) (hX : v ≤ Real.log X) (hp : Primes P)
    (hF : Ends F) (h : SmoothCost (k+1) B F) (hx : 0 ≤ x) :
    v * |raw v P F x| ≤ |raw v P (rem v X F) x| + B*mass X P := by
  have h₁ := harm_le (zero_lt_one.trans_le hv) hx h.down.bound X P
  have he := raw_rem hv hX hp hF h hx
  calc
    _ = |raw v P (rem v X F) x - harm v X P (deriv F) x| := by
      rw [he,add_sub_cancel_left,abs_mul,abs_of_pos (zero_lt_one.trans_le hv)]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl h₁)

theorem raw_bounded (hv : 1 ≤ v) (hX : v ≤ Real.log X) (hp : Primes P)
    (hF : Ends F) (h : SmoothCost (k+2) B F) (hx : 0 ≤ x) :
    |raw v P F x| ≤ 7*B*mass X P := by
  have hb := h.nn
  have hva := zero_lt_one.trans_le hv
  have hh : 1 ≤ X := by
    by_contra! h'
    rw [show X=0 by omega,Nat.cast_zero,Real.log_zero] at hX
    linarith
  have hm := mass_one hh hp
  have ht := raw_le hva hp (rem_ends hva hF h X) hx (rem_cost hv hX hF h).bound
  apply le_of_mul_le_mul_left _ hva
  refine (raw_step hv hX hp hF h hx).trans ((add_le_add ht le_rfl).trans ?_)
  have he : 3*B*(1+v) + B ≤ v*(7*B) := by nlinarith
  refine le_trans ?_ (show (3*B*(1+v)+B)*mass X P ≤ v*(7*B*mass X P) from
    (mul_le_mul_of_nonneg_right he (mass_nn _ _)).trans (le_of_eq (by ring)))
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (by positivity) hm) le_rfl

theorem raw_uniform (hv : 1 ≤ v) (hX : v ≤ Real.log X) (hp : Primes P)
    (hF : Ends F) (h : SmoothCost (k+4) B F) (hx : 0 ≤ x) :
    v * |raw v P F x| ≤ 22*B*mass X P := by
  have ht := raw_bounded hv hX hp (rem_ends (zero_lt_one.trans_le hv) hF h X)
    (rem_cost (k:=k+2) hv hX hF h) hx
  exact (raw_step hv hX hp hF h hx).trans ((add_le_add ht le_rfl).trans (le_of_eq (by ring)))

theorem raw_main (hv : 1 ≤ v) (hX : v ≤ Real.log X) (hp : Primes P)
    (hF : Ends F) (h : SmoothCost (k+6) B F) (hx : 0 ≤ x) :
    v * |v * raw v P F x + harm v X P (deriv F) x| ≤ 66*B*mass X P := by
  rw [add_comm,← raw_rem hv hX hp hF h hx]
  have ht := raw_uniform hv hX hp (rem_ends (zero_lt_one.trans_le hv) hF h X)
    (rem_cost (k:=k+4) hv hX hF h) hx
  exact ht.trans (le_of_eq (by ring))

#print axioms raw_uniform
#print axioms raw_main
end EHReflect.Short
