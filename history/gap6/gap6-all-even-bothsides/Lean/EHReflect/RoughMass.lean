import EHReflect.Calibrate

/-! Inserting a factor j ≤ w is collision-free when all the prime factors
of the other variable exceed w. This yields the needed small-scale bound. -/
noncomputable section
namespace EHReflect.Short
open Finset

variable {X w i j : ℕ} {U V : Finset ℕ} {v : ℝ}

def roughTags (X w : ℕ) (v : ℝ) :=
  (large X w).powerset.filter fun U => Real.log (val U) ≤ v

theorem rough_mem : U ∈ roughTags X w v ↔ U ⊆ large X w ∧ Real.log (val U) ≤ v := by
  rw [roughTags,mem_filter,mem_powerset]

theorem large_coprime (hu : U ⊆ large X w) (hj : j ∈ Icc 1 w) : (val U).Coprime j := by
  rw [val,Nat.coprime_prod_left_iff]
  intro p hp
  obtain ⟨ha,_,hb⟩ := large_mem.mp (hu hp)
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  exact ha.coprime_iff_not_dvd.mpr fun hd => (not_le_of_gt hb) ((Nat.le_of_dvd h₁ hd).trans h₂)

theorem tag_eq (hu : U ⊆ large X w) (hv : V ⊆ large X w) (hi : i ∈ Icc 1 w)
    (hj : j ∈ Icc 1 w) (he : val U*i = val V*j) : U = V ∧ i = j := by
  have hd : val U ∣ val V := (large_coprime hu hj).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right _ _)
  have hd' : val V ∣ val U := (large_coprime hv hi).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right _ _)
  have h := Nat.dvd_antisymm hd hd'
  have hh := val_inj (prime_large X w) (mem_powerset.mpr hu) (mem_powerset.mpr hv) h
  rw [← h] at he
  exact ⟨hh,Nat.eq_of_mul_eq_mul_left (val_pos (fun _ h => prime_large X w _ (hu h))) he⟩

theorem rough_weight (hw : Window X w) (hv : 1 ≤ v) (hl : Real.log w ≤ 2*v) :
    (∑ U ∈ roughTags X w v, 1/(val U:ℝ)) * Real.log w ≤ 4*v := by
  let A := roughTags X w v ×ˢ Icc 1 w
  let g := fun z : Finset ℕ × ℕ => val z.1 * z.2
  have hinj : Set.InjOn g A := by
    intro a ha b hb e
    obtain ⟨ha,h₁⟩ := mem_product.mp ha
    obtain ⟨hb,h₂⟩ := mem_product.mp hb
    exact Prod.ext_iff.mpr (tag_eq (rough_mem.mp ha).1 (rough_mem.mp hb).1 h₁ h₂ e)
  have hpos : ∀ z ∈ A, 0 < g z := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    exact Nat.mul_pos (val_pos (fun _ h => prime_large X w _ ((rough_mem.mp ha).1 h)))
      (mem_Icc.mp hb).1
  have hbound : ∀ z ∈ A, Real.log (g z) ≤ v + Real.log w := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have hu := rough_mem.mp ha
    have hv' : 0 < (val z.1:ℝ) := by
      exact_mod_cast val_pos (S:=z.1) fun _ h => prime_large X w _ (hu.1 h)
    have hj : 0 < (z.2:ℝ) := by exact_mod_cast (mem_Icc.mp hb).1
    rw [show g z = val z.1*z.2 from rfl,Nat.cast_mul,Real.log_mul hv'.ne' hj.ne']
    exact add_le_add hu.2 (Real.log_le_log hj (by exact_mod_cast (mem_Icc.mp hb).2))
  have hs := reciprocal_log A g hinj hpos (by linarith [hw.lower]) hbound
  have hh : Real.log w ≤ ∑ n ∈ Icc 1 w, 1/(n:ℝ) := by
    simpa only [Nat.floor_natCast,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      one_div] using log_le_harmonic_floor (w:ℝ) (Nat.cast_nonneg w)
  refine (mul_le_mul_of_nonneg_left hh (sum_nonneg fun _ _ => by positivity)).trans ?_
  refine le_trans ?_ (hs.trans (by linarith))
  rw [sum_mul_sum]
  unfold A g
  rw [sum_product]
  apply sum_le_sum
  intro U _
  apply sum_le_sum
  intro j _
  rw [Nat.cast_mul,div_mul_div_comm,one_mul]

#print axioms rough_weight
end EHReflect.Short
