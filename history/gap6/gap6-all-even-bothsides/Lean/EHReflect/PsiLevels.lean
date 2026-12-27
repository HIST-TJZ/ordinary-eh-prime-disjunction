import EHReflect.ProperRate

/-! From theta to psi and back, level by level for every fixed real
exponent below one. No enlargement of the hypothesis is used. -/
noncomputable section
namespace EHReflect.Psi
open Short Finset Filter

theorem cofinal {θ : ℝ} (hθ : θ < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ X : ℕ, 1 ≤ X → moduliAt X θ ⊆ moduli X k := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(1-θ))
  let k := m+2
  have hk : 2 ≤ k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm' : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
  have ha : θ ≤ ((k-1:ℕ):ℝ)/k := by
    have hu := (div_lt_iff₀ (by linarith : 0 < 1-θ)).mp (hm.trans_le hm')
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,le_div_iff₀ hk']
    linarith
  refine ⟨k,hk,?_⟩
  intro X hX
  rw [moduli_eq_real X hk]
  intro q hq
  obtain ⟨hq,hle⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hq,hle.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hX : (1:ℝ) ≤ X) ha)⟩

theorem power_error {θ : ℝ} (hθ : θ < 1) (D : ℕ) :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ moduliAt X θ, peak X q * logOne X) ≤ X / (Real.log X)^D := by
  obtain ⟨k,hk,hsub⟩ := cofinal hθ
  filter_upwards [peak_error hk D,eventually_ge_atTop 2] with X hh hx
  have hp := Real.log_pos (by exact_mod_cast (show 1 < X by omega) : (1:ℝ) < X)
  exact (sum_le_sum_of_subset_of_nonneg (hsub X (by omega))
    (fun q _ _ => mul_nonneg (peak_nn X q) (logOne_pos X).le)).trans
    ((le_div_iff₀ (pow_pos hp D)).mpr hh)

abbrev AP := ℕ → ℕ → ℕ → ℝ

def discrepancy (F : AP) (X q : ℕ) : ℝ :=
  (range (q+1)).sup' (by exact ⟨0, by simp⟩) (fun a =>
    if a < q then
      if Nat.Coprime a q then |F X q a - (X:ℝ) / (Nat.totient q:ℝ)| else 0
    else 0)

def Level (F : AP) (θ : ℝ) : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (∑ q ∈ moduliAt X θ, discrepancy F X q) ≤ C * X / (Real.log X)^A

variable {F G : AP}

theorem discrepancy_le (X q : ℕ)
    (h : ∀ a : ℕ, |F X q a - G X q a| ≤ ((fibre (proper X) q a).card:ℝ) * logOne X) :
    discrepancy F X q ≤ discrepancy G X q + peak X q * logOne X := by
  unfold discrepancy
  apply sup'_le
  intro a ha
  apply le_trans _ (add_le_add_right (le_sup' _ ha) _)
  have hn := mul_nonneg (peak_nn X q) (logOne_pos X).le
  by_cases hh : a < q
  · by_cases hc : Nat.Coprime a q
    · rw [if_pos hh,if_pos hc,if_pos hh,if_pos hc,add_comm]
      exact (abs_sub_le _ (G X q a) _).trans (add_le_add_right ((h a).trans
        (mul_le_mul_of_nonneg_right (peak_ge X q hh.le) (logOne_pos X).le)) _)
    · simp [hh,hc,hn]
  · simp [hh,hn]

theorem transfer {θ : ℝ} (hθ : θ < 1)
    (h : ∀ X q a : ℕ, |F X q a - G X q a| ≤ ((fibre (proper X) q a).card:ℝ) * logOne X)
    (he : Level G θ) : Level F θ := by
  intro A
  obtain ⟨C,hC,M,hM⟩ := he A
  obtain ⟨N,hN⟩ := eventually_atTop.mp (power_error hθ A)
  refine ⟨C+1,by positivity,max M N,?_⟩
  intro X hX
  apply (sum_le_sum (s:=moduliAt X θ) fun q _ => discrepancy_le X q (h X q)).trans
  rw [sum_add_distrib]
  exact (add_le_add (hM X (by omega)) (hN X (by omega))).trans_eq (by ring)

theorem level_iff {θ : ℝ} (hθ : θ < 1) :
    Level thetaAP θ ↔ Level psiAP θ := by
  refine ⟨transfer hθ proper_upper,transfer hθ ?_⟩
  intro X q a
  rw [abs_sub_comm]
  exact proper_upper X q a

#print axioms level_iff
end EHReflect.Psi
