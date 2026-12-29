import EHReflect.BalanceHalf

/-! Orient the recurrence along the larger gap. Swapping is performed before choosing the splitting variable. -/
noncomputable section
namespace EHReflect.Moments.Balanced
open MeasureTheory Filter Set Topology

variable {f : Parts → ℝ} {b C E : ℝ} {N : ℕ}

theorem oriented (hf : AllTests f) (hs : SymmetricTest f) (hb : 0 < b) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*b)) (hp : 0 ≤ E)
    (hprev : AlmostTwo (valid f b N (cap C b N)))
    (hcur : AlmostTwo (valid f b (N+1) (cap C b (N+1)+E))) :
    AlmostTwo (fun l => secondVal l ≤ firstVal l →
      valid f b (N+1) (cap C b (N+1)+E/2) l) := by
  intro k
  filter_upwards [side_good hf hs he hd k,hprev.after_ae k,hcur.after_ae k]
    with l hl ha hc
  rintro hxy ⟨n,m,h,h₁,h₂⟩
  obtain ⟨⟨hL,hB,hy,_⟩,hst,hres⟩ := hl
  cases n with
  | zero =>
    rw [pow_zero,one_mul] at h₁
    exact hst.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*C)).trans
      ((increase hC hb _).trans (le_add_of_nonneg_right (show 0 ≤ E/2 by positivity))))
  | succ n =>
    have ht := two_halves (D:=cap C b N) (E:=cap C b (N+1)+E)
      (g:=fun u => side (error f) (after u l)) hy.le (side_after_int hf.error_all hL hB)
    have hl : ∀ᵐ u ∂volume.restrict (Ioc 0 (firstVal l/2)),
        |side (error f) (after u l)| ≤ cap C b N := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc le_rfl (half_le_self hy.le)) ha,ae_restrict_mem measurableSet_Ioc]
        with u hu hu'
      refine hu ⟨n,m,by omega,?_,(after_simple u l).2.trans_le h₂⟩
      rw [(after_simple u l).1]
      rw [pow_succ] at h₁
      linarith only [h₁,hu'.2]
    have hh : ∀ᵐ u ∂volume.restrict (Ioc 0 (firstVal l)),
        |side (error f) (after u l)| ≤ cap C b (N+1)+E := by
      filter_upwards [hc,ae_restrict_mem measurableSet_Ioc] with u hu hu'
      exact hu ⟨n+1,m,h,(after_simple u l).1.trans_le (hu'.2.trans h₁),
        (after_simple u l).2.trans_le h₂⟩
    have hs' := side_recurrence hy.le hres
    have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hC) hb.le
    apply le_of_mul_le_mul_left _ hy
    refine hs'.trans ((add_le_add (show 2*(C*secondVal l)*b ≤ 2*(C*firstVal l)*b by
      linarith only [hr]) (ht hl hh)).trans_eq ?_)
    unfold cap
    push_cast
    ring

theorem contract (hf : AllTests f) (hs : SymmetricTest f) (hb : 0 < b) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*b)) (hp : 0 ≤ E)
    (hprev : AlmostTwo (valid f b N (cap C b N)))
    (hcur : AlmostTwo (valid f b (N+1) (cap C b (N+1)+E))) :
    AlmostTwo (valid f b (N+1) (cap C b (N+1)+E/2)) := by
  have ha := oriented hf hs hb hC he hd hp hprev hcur
  intro k
  filter_upwards [ha k,ae_bring (show 1 ≤ k+1 by omega) zero_le_one le_rfl (ha k),
    first_pair_good k] with l hl hr hg
  rcases le_total (secondVal l) (firstVal l) with h|h
  · exact hl h
  obtain ⟨e₁,e₂,e₃⟩ := swapped hf hs hg.1 hg.2.1
  rintro ⟨n,m,hn,hx,hy⟩
  rw [← e₃]
  exact hr (by rwa [e₁,e₂]) ⟨m,n,by omega,e₁.trans_le hy,e₂.trans_le hx⟩

#print axioms oriented
#print axioms contract
end EHReflect.Moments.Balanced
