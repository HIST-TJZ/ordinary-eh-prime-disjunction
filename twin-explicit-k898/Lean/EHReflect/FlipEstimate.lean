import EHReflect.FlipInflow

/-! The reference value is unchanged when the two divisor assignments are exchanged. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Pack Opened Classical Filter Topology

variable {o : Mode} {X n m k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test}

theorem Test.ShortTest.flip_mean (t : J.ShortTest o X k K δ M) (h : Stage o X δ) :
    |J.flipOutgoing o X k K - J.reference o X k K| ≤
      3 * logOne X * M * (X * cost δ k X) := by
  have hc := cost_nn δ k X
  have hm := t.nn
  rw [flipOutgoing,reference,Mode.ratio,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh := mul_le_mul_of_nonneg_left h.sum_inv
    (show 0 ≤ 3*M*(X*cost δ k X) by positivity)
  refine le_trans ?_ (hh.trans (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro m hi
  have he : normalVolume X 1 * J.main X k K * (o.factorMark X m * (1/(m:ℝ))) =
      o.factorMark X m * (normalVolume X m * J.main X k K) := by
    simp only [normalVolume,Nat.cast_one]
    ring
  have ha := h.allowed.mark_bounds hi
  rw [he,← mul_sub,abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_mul ha.2 (t.flip_open_cost (h.room m hi)) (abs_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))

namespace Test

def flipObserved (J : Test) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  o.count (board X) (fun Y Z => J.actual X k K Z Y)

theorem ShortTest.flip_estimate (t : J.ShortTest o X k K δ M) (h : Stage o X δ) :
    |J.flipObserved o X k K - o.ratio X * J.value X k K| ≤ M * totalError δ k X := by
  have ha := (abs_sub_le (J.flipOriginal o X k K) (J.flipOutgoing o X k K) (J.reference o X k K)).trans
    (add_le_add (t.flip_discard h) (t.flip_mean h))
  have he : J.flipObserved o X k K - o.ratio X * J.value X k K =
      (board X).scale * (J.flipOriginal o X k K - J.reference o X k K) := by
    change (board X).scale * J.flipOriginal o X k K - _ = _
    rw [value,← h.normalized,reference]
    ring
  rw [he,abs_mul,abs_of_nonneg (board X).nn]
  refine (mul_le_mul_of_nonneg_left ha (board X).nn).trans ?_
  have hl := logOne_pos X
  have hd := rejectCost_nn (orderCost k) X
  have hc := cost_nn δ k X
  have hm := t.nn
  have hh := mul_le_mul_of_nonneg_left h.scale_le
    (show 0 ≤ M * (3*logOne X * (rejectCost (orderCost k) X + cost δ k X)) by positivity)
  refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_))
  · ring
  · unfold totalError
    ring

variable {ι : Type*} {u : Filter ι} {S : ι → ℕ} {H : ι → ℝ}
    {a ε : ℝ} {J : ι → Test} {K : ι → Finset ℕ}

theorem flip_upper_at_level (he : EHAt (stride δ)) (ho : o.Allowed) (hd : 0 < δ)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u, GoodBase (S i))
    (ht : ∀ᶠ i in u, (J i).ShortTest o (S i) k (K i) δ M)
    (hb : ∀ᶠ i in u, (J i).value (S i) k (K i) ≤ H i)
    (hv : Tendsto H u (𝓝 a)) (hε : 0 < ε) :
    ∀ᶠ i in u, (J i).flipObserved o (S i) k (K i) ≤ a+ε := by
  have h₁ := ((ho.ratio_limit_at_level he).comp hS).mul hv
  rw [one_mul] at h₁
  have h₂ := ((totalRapid_at_level he k).to_zero.comp hS).const_mul M
  rw [mul_zero] at h₂
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  filter_upwards [ht,hX,hS.eventually (ho.stage hd),hb,
    h₃.eventually (gt_mem_nhds (lt_add_of_pos_right a hε))] with i hi hx hr hu ha
  have hh := (abs_le.mp (hi.flip_estimate (hr hx))).2
  exact le_trans ((sub_le_iff_le_add'.mp hh).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hu (ho.ratio_nn _)) _)) ha.le

end Test

#print axioms Test.ShortTest.flip_estimate
#print axioms Test.flip_upper_at_level
end EHReflect.Arithmetic
