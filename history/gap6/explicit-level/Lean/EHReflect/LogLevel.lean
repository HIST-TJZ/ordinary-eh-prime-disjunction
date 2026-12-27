import EHReflect.MarkedRange

/-! Converting a fixed logarithmic gap to the integer moduli used
by EHAt. The cutoff k depends only on the gap. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

def stride (δ : ℝ) : ℕ := ⌈2/δ⌉₊+2

theorem stride_ge (δ : ℝ) : 2 ≤ stride δ := by unfold stride; omega

theorem stride_margin {δ : ℝ} (hd : 0 < δ) : 2 ≤ (stride δ:ℝ)*δ := by
  rw [← div_le_iff₀ hd]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (show ⌈2/δ⌉₊ ≤ stride δ by unfold stride; omega))

theorem log_moduli {Y q k : ℕ} (hy : 0 < Y) (hq : 0 < q) (hk : 2 ≤ k)
    (he : (k:ℝ)*Real.log q ≤ k * Real.log Y - Real.log Y) : q ∈ moduli Y k := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have ht : (0:ℝ) < Y := by exact_mod_cast hy
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,?_⟩,?_⟩
  · have ha : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hh := (Real.log_le_log_iff hp ht).mp
      (le_of_mul_le_mul_left (he.trans (sub_le_self _ (Real.log_natCast_nonneg _))) ha)
    exact_mod_cast hh
  · have h : (q:ℝ)^k ≤ (Y:ℝ)^(k-1) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,
        Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,sub_mul,one_mul]
      exact he
    exact_mod_cast h

theorem layer_size {X : ℕ} {S : Finset ℕ} (hs : S ∈ deck (Short.below (pre X)) (layers X)) :
    Real.log (Short.val S) ≤ Real.log (pre X) * layers X := by
  obtain ⟨ha,hb⟩ := deck_mem.mp hs
  have hh := primes_mono (prime_below _) ha
  rw [← sum_log_val hh]
  calc
    _ ≤ ∑ _ ∈ S, Real.log (pre X) := sum_le_sum fun p hp =>
      Real.log_le_log (by exact_mod_cast (hh p hp).pos)
        (by exact_mod_cast (below_mem.mp (ha hp)).2)
    _ = Real.log (pre X) * S.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (Real.log_natCast_nonneg _)

#print axioms log_moduli
#print axioms layer_size
end EHReflect.Arithmetic
