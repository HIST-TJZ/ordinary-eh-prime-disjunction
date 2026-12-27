import EHReflect.ResolutionCutoff
import EHReflect.LogLevel

/-! Monotonicity of the ordinary progression hypothesis and a uniform
choice of level above any specified positive resolution. -/
noncomputable section
namespace EHReflect
open Finset Filter

theorem EHAt.weaken {k K : ℕ} (he : EHAt K) (hk : 2 ≤ k) (h : k ≤ K) : EHAt k := by
  intro D
  obtain ⟨C,hC,h₀⟩ := he D
  refine ⟨C,hC,?_⟩
  filter_upwards [h₀] with X hX
  have hs : moduli X k ⊆ moduli X K := by
    intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨ha,?_⟩
    calc
      q^K = q^k * q^(K-k) := by rw [← pow_add,Nat.add_sub_of_le h]
      _ ≤ X^(k-1) * X^(K-k) :=
        Nat.mul_le_mul hb (Nat.pow_le_pow_left (mem_Icc.mp ha).2 _)
      _ = X^(K-1) := by rw [← pow_add,show k-1+(K-k)=K-1 by omega]
  exact (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hs
    (fun q _ _ => maxErr_nonneg X q)) (pow_nonneg (Real.log_natCast_nonneg X) D)).trans hX

namespace Resolution
open Arithmetic Path

def level (n : ℕ) := 2*n+2

theorem stride_le {n : ℕ} (hn : 64 ≤ n) {b : ℝ} (h : rad n ≤ b) :
    stride b ≤ level n := by
  have hp := cast_pos (show 2 ≤ n by omega)
  have hb := lt_of_lt_of_le (rad_pos (show 2 ≤ n by omega)) h
  apply Nat.add_le_add_right
  apply Nat.ceil_le.mpr
  push_cast
  rw [div_le_iff₀ hb]
  have ht := (div_le_iff₀ hp).mp h
  linarith only [ht]

theorem supported {n : ℕ} (hn : 64 ≤ n) (he : EHAt (level n))
    {b : ℝ} (h : rad n ≤ b) : EHAt (stride b) :=
  he.weaken (stride_ge _) (stride_le hn h)

#print axioms supported
end Resolution
end EHReflect
