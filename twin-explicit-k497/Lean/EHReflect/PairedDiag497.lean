import EHReflect.PairedHarm497
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace EHReflect.Short
open Finset

theorem tag_mem_nat497 {X w : ℕ} {v : ℝ} {U : Finset ℕ} (hx : 0<X) (hv : v≤Real.log X)
    (hU : U∈roughTags X w v) : val U∈roughNat497 X w v := by
  obtain ⟨hu,ht⟩ := rough_mem.mp hU
  have hP : Primes U := fun _ he => prime_large _ _ _ (hu he)
  have hp := val_pos hP
  have hX : val U≤X := by
    by_contra! h
    exact (not_lt_of_ge (ht.trans hv)) (Real.log_lt_log (by exact_mod_cast hx) (by exact_mod_cast h))
  apply mem_filter.mpr
  refine ⟨avoid_mem.mpr ⟨⟨hp,hX⟩,?_⟩,ht⟩
  intro p hbelow hd
  have hpm := Nat.mem_primeFactors.mpr ⟨prime_below _ _ hbelow,hd,hp.ne'⟩
  rw [val_factors hP] at hpm
  exact (not_le_of_gt (large_mem.mp (hu hpm)).2.2) (below_mem.mp hbelow).2

theorem Window.paired_diag_upper497 {X w k : ℕ} (h : Window X w)
    {v B : ℝ} {F : ℝ→ℝ} (hv : 1≤v) (hX : v≤Real.log X)
    (hl : Real.log w≤2*v) (hF : Ends F) (hc : SmoothCost (k+6) B F) :
    let e := 22*B*((66+5*Real.log w)/v + Real.log X/w)
    v/D X w*squareKernel v (large X w) F ≤
      D X w/v * (∑ r ∈ roughNat497 X w v, (deriv F (part v r))^2/r) + 72*e*(2*B+e) := by
  classical
  let e := 22*B*((66+5*Real.log w)/v + Real.log X/w)
  have hp : 0<v := by linarith
  have hB := hc.nn
  have he : 0≤e := by dsimp [e]; positivity
  have hD := h.D_pos
  have hL : 0<Real.log w := by linarith [h.lower]
  let S := roughTags X w v
  have hsum : ∑ U ∈ S, (deriv F (part v (val U)))^2/(val U:ℝ) ≤
      ∑ r ∈ roughNat497 X w v, (deriv F (part v r))^2/r := by
    have hinj : Set.InjOn val S := by
      intro U hU V hV heq
      exact val_inj (prime_large X w) (mem_powerset.mpr (rough_mem.mp hU).1) (mem_powerset.mpr (rough_mem.mp hV).1) heq
    have hsub : S.image val ⊆ roughNat497 X w v := by
      intro n hn
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hn
      have hXp : 0<X := by
        by_contra! hx
        have hw : w=0 := by have := h.le; omega
        have hh := h.lower
        rw [hw,Nat.cast_zero,Real.log_zero] at hh
        linarith
      exact tag_mem_nat497 hXp hX hU
    calc
      _ = ∑ r ∈ S.image val, (deriv F (part v r))^2/(r:ℝ) := (sum_image (f:=fun r : ℕ => (deriv F (part v r))^2/(r:ℝ)) (fun _ h₁ _ h₂ he=>hinj h₁ h₂ he)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
  have hs : v/D X w*squareKernel v (large X w) F ≤
      D X w/v * (∑ U ∈ S, (deriv F (part v (val U)))^2/(val U:ℝ)) +
      D X w/v * (∑ U ∈ S, 1/(val U:ℝ)) * (e*(2*B+e)) := by
    rw [square_roughTags hp hF,mul_sum,mul_sum,mul_sum,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro U hU
    obtain ⟨hu,ht⟩ := rough_mem.mp hU
    have hP : Primes U := fun _ he => prime_large _ _ _ (hu he)
    have hval : 0<(val U:ℝ) := by exact_mod_cast val_pos hP
    let a := raw v (large X w \ U) F (part v (val U))
    let z := deriv F (part v (val U))
    have hraw : |v/D X w*a+z| ≤ e := h.marked_raw497 hu (ht.trans hX) hv hX hF hc (part_nn hp _)
    have hz : |z|≤B := hc.down.bound _ (part_nn hp _)
    have ha : |v/D X w*a|≤|z|+e := by
      have h := abs_sub (v/D X w*a+z) z
      rw [add_sub_cancel_right] at h
      linarith
    have hsq : (v/D X w*a)^2 ≤ z^2+e*(2*B+e) := by
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) ha 2
      rw [sq_abs] at h₁
      have h₂ := mul_le_mul_of_nonneg_left hz (show 0≤2*e by positivity)
      nlinarith [sq_abs z]
    have hdiag := diagTerm_le hP v (large X w) F
    refine (mul_le_mul_of_nonneg_left hdiag (div_nonneg hp.le hD.le)).trans ?_
    have hh := mul_le_mul_of_nonneg_left hsq (show 0≤D X w/v/(val U:ℝ) by positivity)
    convert hh using 1 <;> dsimp [a,z] <;> field_simp <;> ring
  have hwt : D X w/v * (∑ U ∈ S, 1/(val U:ℝ))≤72 := by
    have hh := (le_div_iff₀ hL).mpr (rough_weight h hv hl)
    calc
      D X w/v * (∑ U ∈ S, 1/(val U:ℝ)) ≤ D X w/v * (4*v/Real.log w) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 4*D X w/Real.log w := by field_simp; ring
      _ ≤ 72 := (div_le_iff₀ hL).mpr (by linarith [h.D_le])
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) (by
    have hh := mul_le_mul_of_nonneg_right hwt (show 0≤e*(2*B+e) by positivity)
    convert hh using 1 <;> ring))

#print axioms Window.paired_diag_upper497
end EHReflect.Short
