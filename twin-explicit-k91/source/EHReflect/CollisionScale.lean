import EHReflect.CollisionMoment

/-! U = X^(1/(4k)). The factor saved after summing over moduli
beats every fixed logarithmic power. -/
noncomputable section
namespace EHReflect.Psi
open Short Finset Filter

def root (k X : ℕ) : ℝ := (X:ℝ) ^ (1 / ((4*k:ℕ):ℝ))

variable {k X : ℕ}

theorem root_pow (hk : 2 ≤ k) (X : ℕ) : (root k X)^(4*k) = X := by
  have hp : ((4*k:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show 4*k ≠ 0 by omega)
  rw [root,← Real.rpow_mul_natCast (Nat.cast_nonneg _),one_div,inv_mul_cancel₀ hp,Real.rpow_one]

theorem root_ge (hx : 1 ≤ X) (k : ℕ) : 1 ≤ root k X :=
  Real.one_le_rpow (by exact_mod_cast hx) (by positivity)

theorem root_half (hk : 2 ≤ k) (X : ℕ) : ((root k X)^2)^k = Real.sqrt X := by
  have he : (((root k X)^2)^k)^2 = X := by
    rw [← pow_mul,← pow_mul,show 2*(k*2) = 4*k by omega,root_pow hk]
  exact (Real.sqrt_sq (pow_nonneg (sq_nonneg (root k X)) k)).symm.trans (congrArg _ he)

theorem card_moduli (hk : 2 ≤ k) (X : ℕ) :
    ((moduli X k).card:ℝ) * (root k X)^4 ≤ X := by
  by_cases hh : (moduli X k).Nonempty
  · let m := (moduli X k).max' hh
    have hm : m ∈ moduli X k := max'_mem _ _
    have hsub : moduli X k ⊆ Icc 1 m := by
      intro q hq
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hq).1).1,le_max' _ _ hq⟩
    have hc : (moduli X k).card ≤ m := by
      simpa [Nat.card_Icc] using card_le_card hsub
    apply (mul_le_mul_of_nonneg_right (show ((moduli X k).card:ℝ) ≤ m by exact_mod_cast hc)
      (show 0 ≤ (root k X)^4 by positivity)).trans
    have hu : (m:ℝ)^k ≤ (X:ℝ)^(k-1) := by exact_mod_cast (mem_filter.mp hm).2
    apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (Nat.cast_nonneg X)
    rw [mul_pow,← pow_mul,root_pow hk]
    exact (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans_eq
      (by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)])
  · rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,zero_mul]
    positivity

theorem root_rapid (hk : 2 ≤ k) : Rapid (fun X => 1/root k X) := by
  intro D
  filter_upwards [Rapid.sizeInv (D*(4*k)),eventually_ge_atTop 1] with X hp hx
  have hu := root_ge hx k
  have hr := zero_lt_one.trans_le hu
  have hp' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [abs_of_pos (one_div_pos.mpr hr)]
  apply le_of_pow_le_pow_left₀ (by omega : 4*k ≠ 0) zero_le_one
  rw [mul_pow,one_div,inv_pow,root_pow hk,← pow_mul,one_pow]
  rwa [abs_of_pos (one_div_pos.mpr hp'),one_div] at hp

#print axioms card_moduli
#print axioms root_rapid
end EHReflect.Psi
