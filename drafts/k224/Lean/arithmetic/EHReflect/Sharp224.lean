import EHReflect.SharpOpen
import EHReflect.Aux224

noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
variable {X w n : ℕ} {v B x s : ℝ} {U P : Finset ℕ} {T : Finset (Finset ℕ)} {F g : ℝ → ℝ}
theorem unroll_le224 (hp : Primes P) (ht : ∀ U ∈ T, U ⊆ P) (hv : 0 < v)
    (hx : v ≤ Real.log X) (hg : ∀ t≥0, g t ≤ 0) (he : Ends g) :
    (∑ U ∈ T, 1/(Short.val U:ℝ) * (-harm v X (P \ U) g (part v (Short.val U)))) ≤
      -harm v X ∅ g 0 := by
  rw [unroll hp ht,harm,avoid_empty,← sum_neg_distrib]
  simp only [zero_add,neg_div]
  let A := (openTags X P T).image code
  have h : ∑ m ∈ A ∩ Finset.Icc 1 X, -(g (part v m)/m) =
      ∑ m ∈ A, -(g (part v m)/m) := by
    apply sum_subset inter_subset_left
    intro m hm hm'
    have ht : m < 1 ∨ X < m := by
      by_contra! h
      exact hm' (mem_inter.mpr ⟨hm,mem_Icc.mpr h⟩)
    rcases ht with h|h
    · rw [show m=0 by omega];simp
    · rw [he _ (part_big hv hx h.le)];simp
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun m _ _ =>
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (hg _ (part_nn hv m)) (Nat.cast_nonneg _))
theorem harm_neg224 (hg : ∀ x≥0, deriv F x ≤ 0) (v : ℝ) (hv : 0<v) (X : ℕ) (P : Finset ℕ) (x : ℝ) (ht : 0≤x) :
    harm v X P (deriv F) x ≤ 0 :=
  sum_nonpos fun n _ => div_nonpos_of_nonpos_of_nonneg (hg _ (add_nonneg ht (part_nn hv n))) (Nat.cast_nonneg n)

theorem split224 (hv : 1 ≤ v) (hx : v ≤ Real.log X) (hp : Primes P)
    (he : Ends F) (h : SmoothCost 6 B F) (hg : ∀ x≥0, deriv F x ≤ 0)
    (hs : ∀ x≥0, |deriv F x| ≤ s) (hb : 660000*B ≤ v) (ht : 0 ≤ x) :
    v*|raw v P F x| ≤ (s+eps)*Short.mass X P ∧
    v*|raw v P F x| ≤ -harm v X P (deriv F) x + eps*Short.mass X P := by
  have hv' := zero_lt_one.trans_le hv
  have h₁ := raw_main (k:=0) hv hx hp he h ht
  have h₂ : |v*raw v P F x + harm v X P (deriv F) x| ≤ eps*Short.mass X P := by
    apply le_of_mul_le_mul_left _ hv'
    unfold eps
    linarith only [h₁,mul_le_mul_of_nonneg_right hb (mass_nn X P)]
  have h₃ := abs_sub (v*raw v P F x + harm v X P (deriv F) x) (harm v X P (deriv F) x)
  have h₄ := harm_le hv' ht (fun t ht => hs t ht) X P
  rw [add_sub_cancel_right,abs_mul,abs_of_pos hv'] at h₃
  refine ⟨by linarith only [h₂,h₃,h₄],?_⟩
  rw [abs_of_nonpos (harm_neg224 hg _ hv' _ _ _ ht)] at h₃
  linarith only [h₂,h₃]
theorem diagonal224 (hv : 1 ≤ v) (hx : v ≤ Real.log X) (hp : Primes P)
    (he : Ends F) (h : SmoothCost 6 B F) (hg : ∀ x≥0, deriv F x ≤ 0)
    (hs : ∀ x≥0, |deriv F x| ≤ s) (hs₀ : 0≤s) (hb : 660000*B ≤ v) (hu : U ⊆ P) :
    v^2*diagTerm v P F U ≤ ((s+eps)*Short.mass X P) *
       (1/(Short.val U:ℝ)*debit v X P F U) := by
  have hv' := zero_lt_one.trans_le hv
  let R := v*|raw v (P \ U) F (part v (Short.val U))|
  have hu' : Primes U := fun p e => hp _ (hu e)
  have h₀ : 0 < (Short.val U:ℝ) := by exact_mod_cast val_pos hu'
  obtain ⟨h₁,h₂⟩ := split224 hv hx (P:=P \ U) (fun p e => hp _ (mem_sdiff.mp e).1)
    he h hg hs hb (part_nn hv' (Short.val U))
  have h₃ : tot U*R ≤ ((s+eps)*Short.mass X P)*Short.val U := by
    apply (mul_le_mul_of_nonneg_left h₁ (tot_nn hu')).trans
    have hh := mul_le_mul_of_nonneg_left (remove_mass hp hu X)
      (show 0 ≤ s+eps by unfold eps; positivity)
    linarith only [hh]
  have hr : 0 ≤ R := mul_nonneg hv'.le (abs_nonneg _)
  have h₄ := mul_le_mul h₃ h₂ hr ((mul_nonneg (tot_nn hu') hr).trans h₃)
  have h₅ := mul_le_mul_of_nonneg_right h₄ (sq_nonneg (1/(Short.val U:ℝ)))
  rw [diagTerm,mul_pow,← sq_abs (coeff U),coeff_abs]
  unfold debit
  unfold R at h₅
  convert h₅ using 1
  · rw [← sq_abs (raw _ _ _ _)]
    ring
  · field_simp;ring
theorem debit_sum224 (hw : Window X w) (hv : 1 ≤ v) (hx : v ≤ Real.log X)
    (hl : Real.log w ≤ 2*v) (he : Ends F) (h : SmoothCost 6 B F)
    (hf : F 0 = 1) (hg : ∀ x≥0, deriv F x ≤ 0) (hb : 660000*B ≤ v) :
    ∑ U ∈ roughTags X w v, 1/(Short.val U:ℝ)*debit v X (large X w) F U ≤
      (1009/1000)*v := by
  have hv' := zero_lt_one.trans_le hv
  have hm := unroll_le224 (T:=roughTags X w v) (prime_large X w)
    (fun _ hu => (rough_mem.mp hu).1) hv' hx hg (he.down (k:=5) h)
  have hh := hm.trans (full_harmonic hv hx he h hf)
  have hr := mass_sum hw hv hx hl
  simp only [debit,mul_add,sum_add_distrib]
  apply (add_le_add hh (le_refl _)).trans
  simp_rw [mul_left_comm (1/(_ : ℝ)) eps,← mul_sum]
  unfold eps
  linarith only [hb,hr,hv']

theorem square224 (hw : Window X w) (hv : 1 ≤ v) (hx : v ≤ Real.log X)
    (hl : Real.log w ≤ 2*v) (he : Ends F) (h : SmoothCost 6 B F)
    (hf : F 0 = 1) (hg : ∀ x≥0, deriv F x ≤ 0)
    (hs : ∀ x≥0, |deriv F x| ≤ s) (hs₀ : 0≤s) (hb : 660000*B ≤ v) :
    v*squareKernel v (large X w) F ≤ ((s+eps)*(1009/1000))*D X w := by
  have hv' := zero_lt_one.trans_le hv
  have heps : 0 ≤ s+eps := by unfold eps; positivity
  apply le_of_mul_le_mul_left _ hv'
  rw [← mul_assoc,← sq,square_roughTags hv' he]
  have hi := sum_le_sum (s:=roughTags X w v) (fun U hU =>
    diagonal224 hv hx (prime_large X w) he h hg hs hs₀ hb (rough_mem.mp hU).1)
  rw [← mul_sum,← mul_sum] at hi
  apply hi.trans
  apply (mul_le_mul_of_nonneg_left (debit_sum224 hw hv hx hl he h hf hg hb)
    (mul_nonneg heps hw.D_pos.le)).trans
  ring_nf
  linarith

theorem guard224 {F : ℝ → ℝ} {s C : ℝ}
    (he : Ends F) (hcost : ∃ B, SmoothCost 6 B F) (hf : F 0=1)
    (hg : ∀ x≥0, deriv F x≤0) (hs : ∀ x≥0, |deriv F x|≤s)
    (hs₀ : 0≤s) (hc : (s+eps)*(1009/1000)≤C) :
    ∀ᶠ X in atTop, ∀ b, Sized X b →
      0≤Test.norm X (Lane.squared (fun t => F (t/b))) ∧
      Test.norm X (Lane.squared (fun t => F (t/b)))≤C/b := by
  obtain ⟨B,hB⟩ := hcost
  filter_upwards [window_eventual,
    pre_log_top.eventually (eventually_ge_atTop (1320000*B))] with X hw hv
  intro b hb
  change 0≤factor X * (Lane.squared (fun t => F (t/b))).kernel X ∧ factor X * (Lane.squared (fun t => F (t/b))).kernel X≤C/b
  rw [Lane.squared_scaled X b F]
  have hn := hw.D_pos
  have hx : b*Real.log X ≤ Real.log X := mul_le_of_le_one_left hw.log_pos.le hb.le
  have hp := square224 hw hb.large hx hb.pre_le he hB hf hg hs hs₀
    (by linarith only [hv,hb.pre_le])
  have hq := hp.trans (mul_le_mul_of_nonneg_right hc hn.le)
  refine ⟨mul_nonneg (factor_pos hw).le (Short.square_nn (prime_large _ _) _ _),?_⟩
  rw [paired,factor,div_mul_eq_mul_div,div_le_div_iff₀ hn hb.pos]
  convert hq using 1
  ring

theorem aux_guard224 :
    ∀ᶠ X in atTop, ∀ b, Sized X b →
      0≤Test.norm X (Lane.squared (fun t => Aux224.aux (t/b))) ∧
      Test.norm X (Lane.squared (fun t => Aux224.aux (t/b)))≤(101/100)/b := by
  apply guard224 Aux224.aux_ends (Aux224.aux_cost 6) Aux224.aux_zero
    (fun x _ => Aux224.aux_negative x) (fun x _ => Aux224.aux_slope x)
    (by norm_num)
  norm_num [eps]

#print axioms square224
#print axioms guard224
#print axioms aux_guard224
end EHReflect.Resolution.Sharp
