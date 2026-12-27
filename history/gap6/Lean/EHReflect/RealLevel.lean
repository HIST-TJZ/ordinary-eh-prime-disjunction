import EHReflect.Conclusion

/-! Real exponents and the exact ordinary EH convention. -/

noncomputable section
namespace EHReflect
open Filter Finset

def moduliAt (X : ℕ) (θ : ℝ) : Finset ℕ :=
  (Icc 1 X).filter fun q => (q : ℝ) ≤ (X : ℝ)^θ

def RealLevelEH : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ A : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ q ∈ moduliAt X θ, maxErr X q) ≤ C * X / (Real.log X)^A

theorem maxErr_attained (X : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ a : ℕ, a < q ∧ Nat.Coprime a q ∧
      maxErr X q = |thetaAP X q a - (X:ℝ) / (Nat.totient q:ℝ)| := by
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup'
    (s := range (q+1)) (by exact ⟨0,by simp⟩) (fun r => if r < q then err X q r else 0)
  change maxErr X q = _ at ha
  by_cases h : a < q ∧ Nat.Coprime a q
  · exact ⟨a,h.1,h.2, by rw [ha,if_pos h.1,err,if_pos h.2]⟩
  have h0 : maxErr X q = 0 := by
    rw [ha]
    split_ifs with h'
    · exact if_neg fun h'' => h ⟨h',h''⟩
    · rfl
  have hu : ∃ u : ℕ, u < q ∧ Nat.Coprime u q := by
    by_cases he : q = 1
    · exact ⟨0,by omega,(Nat.coprime_zero_left q).mpr he⟩
    · exact ⟨1,by omega,Nat.coprime_one_left q⟩
  obtain ⟨u,hu,hc⟩ := hu
  exact ⟨u,hu,hc,le_antisymm (h0.le.trans (abs_nonneg _)) (le_maxErr hu hc)⟩

theorem moduli_eq_real (X : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    moduli X k = moduliAt X (((k-1:ℕ):ℝ)/k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  ext q
  simp only [mem_filter,moduli,moduliAt]
  have h : (q:ℝ) ≤ (X:ℝ)^(((k-1:ℕ):ℝ)/k) ↔ q^k ≤ X^(k-1) := by
    rw [← Real.rpow_le_rpow_iff (by positivity : (0:ℝ) ≤ q)
      (by positivity : (0:ℝ) ≤ (X:ℝ)^(((k-1:ℕ):ℝ)/k)) hk',
      Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ X),
      div_mul_cancel₀ _ hk'.ne', Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  rw [h]

theorem ordinary_iff_real : OrdinaryEH ↔ RealLevelEH := by
  constructor
  · intro he θ _ hθ A
    obtain ⟨m,hm⟩ := exists_nat_gt (1/(1-θ))
    let k := m+2
    have hk : 2 ≤ k := by omega
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hm' : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
    have ha : θ ≤ ((k-1:ℕ):ℝ)/k := by
      have hu := (div_lt_iff₀ (by linarith : 0 < 1-θ)).mp (hm.trans_le hm')
      rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,le_div_iff₀ hk']
      linarith
    obtain ⟨C,hC,h⟩ := he k hk A
    obtain ⟨X₀,hx⟩ := eventually_atTop.mp h
    refine ⟨C,hC,max 2 X₀,?_⟩
    intro X hX
    have hp : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    have hl := Real.log_pos hp
    have hsub : moduliAt X θ ⊆ moduli X k := by
      rw [moduli_eq_real X hk]
      intro q hq
      obtain ⟨hq,hle⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq,hle.trans (Real.rpow_le_rpow_of_exponent_le hp.le ha)⟩
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => maxErr_nonneg X q))).trans
        ((le_div_iff₀ (pow_pos hl A)).mpr (hx X (by omega)))
  · intro he k hk A
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have ha : (0:ℝ) < ((k-1:ℕ):ℝ)/k :=
      div_pos (by exact_mod_cast (show 0 < k-1 by omega)) hk'
    have hl : ((k-1:ℕ):ℝ)/k < 1 := by
      rw [div_lt_one hk']
      exact_mod_cast (show k-1 < k by omega)
    obtain ⟨C,hC,X₀,h⟩ := he _ ha hl A
    refine ⟨C,hC,eventually_atTop.mpr ⟨max 2 X₀,?_⟩⟩
    intro X hX
    have hp : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    rw [moduli_eq_real X hk]
    exact (le_div_iff₀ (pow_pos (Real.log_pos hp) A)).mp (h X (by omega))

#print axioms ordinary_iff_real
#print axioms maxErr_attained
end EHReflect
