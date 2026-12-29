import EHReflect.Normalized

noncomputable section
namespace EHReflect.Short
open Finset

theorem avoid_anti497 {P Q : Finset ℕ} (h : P ⊆ Q) (X : ℕ) :
    avoid X Q ⊆ avoid X P := by
  intro n hn
  obtain ⟨hr,ha⟩ := avoid_mem.mp hn
  exact avoid_mem.mpr ⟨hr,fun p hp => ha p (h hp)⟩

theorem Window.cost_extra497 {X w : ℕ} (h : Window X w) {U : Finset ℕ}
    (hu : U ⊆ large X w) (hl : Real.log (val U) ≤ Real.log X) :
    cost U ≤ Real.log X / w := by
  have hp : Primes U := fun p e => prime_large _ _ _ (hu e)
  refine le_trans ?_ (div_le_div_of_nonneg_right hl h.pos.le)
  rw [← sum_log_val hp,Finset.sum_div]
  apply sum_le_sum
  intro p he
  have hp' : (w:ℝ)+1 ≤ p := by exact_mod_cast (large_mem.mp (hu he)).2.2
  exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) h.pos (by linarith)

theorem Window.mass_diff497 {X w : ℕ} (h : Window X w) {U : Finset ℕ}
    (hu : U ⊆ large X w) (hl : Real.log (val U) ≤ Real.log X) :
    0 ≤ mass X (large X w \ U) - D X w ∧
    mass X (large X w \ U) - D X w ≤ mass X (large X w \ U) * (Real.log X / w) := by
  let R := large X w
  let A := avoid X (R \ U)
  let D₀ := avoid X R
  have hsub : D₀ ⊆ A := avoid_anti497 sdiff_subset X
  have hdown := avoid_down X (R \ U)
  have hwt : wt D₀ ≤ wt A := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  have hD : D X w = wt D₀ := rfl
  have hA : mass X (large X w \ U) = wt A := rfl
  rw [hD,hA]
  constructor
  · linarith
  have he : wt A - wt D₀ = ∑ n ∈ A \ D₀, 1/(n:ℝ) := by
    unfold wt
    linarith [Finset.sum_sdiff (f:=fun n : ℕ => 1/(n:ℝ)) hsub]
  rw [he]
  have hpoint (n : ℕ) (hn : n ∈ A \ D₀) :
      1/(n:ℝ) ≤ ∑ p ∈ U, (n.factorization p:ℝ)/n := by
    have ha := (mem_sdiff.mp hn).1
    have hd := (mem_sdiff.mp hn).2
    obtain ⟨hr,havoid⟩ := avoid_mem.mp ha
    have hex : ∃ p ∈ U, p ∣ n := by
      by_contra! hno
      apply hd
      apply avoid_mem.mpr
      refine ⟨hr,?_⟩
      intro p hp
      by_cases hp' : p ∈ U
      · exact hno p hp'
      · exact havoid p (mem_sdiff.mpr ⟨hp,hp'⟩)
    obtain ⟨p,hp,hpn⟩ := hex
    have hp' := prime_large X w p (hu hp)
    have hnpos := (hdown n ha).1
    have hf := hp'.factorization_pos_of_dvd hnpos.ne' hpn
    have hf' : (1:ℝ) ≤ n.factorization p := by exact_mod_cast hf
    exact (div_le_div_of_nonneg_right hf' (Nat.cast_nonneg _)).trans
      (single_le_sum (f:=fun q : ℕ => (n.factorization q:ℝ)/n) (fun q _ => by positivity) hp)
  refine (sum_le_sum hpoint).trans ?_
  rw [sum_comm]
  have h1 : ∑ p ∈ U, ∑ n ∈ A \ D₀, (n.factorization p:ℝ)/n ≤ ∑ p ∈ U, orderWt A p := by
    apply sum_le_sum
    intro p hp
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)
  refine h1.trans ?_
  have h2 : ∑ p ∈ U, orderWt A p ≤ ∑ p ∈ U, wt A / ((p:ℝ)-1) := by
    exact sum_le_sum fun p hp => order_le hdown (prime_large X w p (hu hp))
  refine h2.trans ?_
  have h3 : ∑ p ∈ U, wt A / ((p:ℝ)-1) ≤ wt A * cost U := by
    rw [cost,mul_sum]
    apply sum_le_sum
    intro p hp
    have hw : w < p := (large_mem.mp (hu hp)).2.2
    have hlog : 1 ≤ Real.log p := h.lower.trans (Real.log_le_log h.pos (by exact_mod_cast hw.le))
    have hp1 : (1:ℝ)<p := by exact_mod_cast (prime_large X w p (hu hp)).one_lt
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [wt_nn A]) (by linarith)
  exact h3.trans (mul_le_mul_of_nonneg_left (h.cost_extra497 hu hl) (wt_nn _))

theorem Window.marked_ratio497 {X w : ℕ} (h : Window X w) {U : Finset ℕ}
    (hu : U ⊆ large X w) (hl : Real.log (val U) ≤ Real.log X) :
    1 ≤ mass X (large X w \ U)/D X w ∧
    mass X (large X w \ U)/D X w ≤ 1+22*(Real.log X/w) := by
  have hd := h.D_pos
  have hh := h.mass_diff497 hu hl
  have hu' := h.mass_extra hu hl
  have hl' := D_lower h.le
  have hw := h.pos
  have hr : 0 ≤ Real.log X/w := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    linarith only [hh.1]
  · rw [div_le_iff₀ hd]
    have hb := mul_le_mul_of_nonneg_right (hu'.trans (mul_le_mul_of_nonneg_left hl' (by norm_num : (0:ℝ)≤22))) hr
    nlinarith only [hh.2,hb]

#print axioms avoid_anti497
#print axioms Window.cost_extra497
#print axioms Window.mass_diff497
#print axioms Window.marked_ratio497
end EHReflect.Short
