import EHReflect.PairedDecomp497
noncomputable section
namespace EHReflect.Short
open Finset

def roughNat497 (X w : ℕ) (v : ℝ) :=
  (rough497 X w).filter fun n : ℕ => Real.log n ≤ v

theorem small_smooth497 {X w j : ℕ} (hw : w≤X) (hj : j∈Icc 1 w) :
    j∈smooth497 X w := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  apply avoid_mem.mpr
  refine ⟨⟨h₁,h₂.trans hw⟩,?_⟩
  intro p hp hd
  exact (not_le_of_gt (large_mem.mp hp).2.2) ((Nat.le_of_dvd h₁ hd).trans h₂)

theorem rough_nat_weight497 {X w : ℕ} {v : ℝ} (hw : Window X w)
    (hv : 1≤v) (hl : Real.log w≤2*v) :
    (∑ r ∈ roughNat497 X w v, 1/(r:ℝ))*Real.log w ≤ 4*v := by
  let A := roughNat497 X w v ×ˢ Icc 1 w
  let g := fun z : ℕ × ℕ => z.2*z.1
  have hinj : Set.InjOn g A := by
    intro a ha b hb e
    obtain ⟨ha,h₁⟩ := mem_product.mp ha
    obtain ⟨hb,h₂⟩ := mem_product.mp hb
    have hh := smooth_rough_inj497 (small_smooth497 hw.le h₁)
      (mem_filter.mp ha).1 (small_smooth497 hw.le h₂) (mem_filter.mp hb).1 e
    exact Prod.ext_iff.mpr ⟨hh.2,hh.1⟩
  have hpos : ∀ z ∈ A, 0 < g z := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    exact Nat.mul_pos (mem_Icc.mp hb).1 (avoid_mem.mp (mem_filter.mp ha).1).1.1
  have hbound : ∀ z ∈ A, Real.log (g z) ≤ v + Real.log w := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have hr : 0 < (z.1:ℝ) := by exact_mod_cast (avoid_mem.mp (mem_filter.mp ha).1).1.1
    have hj : 0 < (z.2:ℝ) := by exact_mod_cast (mem_Icc.mp hb).1
    rw [show g z = z.2*z.1 from rfl,Nat.cast_mul,Real.log_mul hj.ne' hr.ne']
    exact by linarith [Real.log_le_log hj (by exact_mod_cast (mem_Icc.mp hb).2 : (z.2:ℝ)≤w), (mem_filter.mp ha).2]
  have hs := reciprocal_log A g hinj hpos (by linarith [hw.lower]) hbound
  have hh : Real.log w ≤ ∑ n ∈ Icc 1 w, 1/(n:ℝ) := by
    simpa only [Nat.floor_natCast,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      one_div] using log_le_harmonic_floor (w:ℝ) (Nat.cast_nonneg w)
  refine (mul_le_mul_of_nonneg_left hh (sum_nonneg fun _ _=>by positivity)).trans ?_
  refine le_trans ?_ (hs.trans (by linarith))
  rw [sum_mul_sum]
  unfold A g
  rw [sum_product]
  apply sum_le_sum
  intro r _
  apply sum_le_sum
  intro j _
  rw [Nat.cast_mul,div_mul_div_comm,one_mul,mul_comm]

#print axioms rough_nat_weight497
end EHReflect.Short
