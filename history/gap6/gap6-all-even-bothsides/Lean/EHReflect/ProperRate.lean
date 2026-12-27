import EHReflect.CollisionScale

/-! The worst progression can be chosen separately at every modulus. -/
noncomputable section
namespace EHReflect.Psi
open Short Finset Filter

def peak (X q : ℕ) :=
  (range (q+1)).sup' (by exact ⟨0, by simp⟩)
    (fun a => ((fibre (proper X) q a).card:ℝ))

theorem peak_ge (X q : ℕ) {a : ℕ} (ha : a ≤ q) :
    ((fibre (proper X) q a).card:ℝ) ≤ peak X q :=
  le_sup' (fun b => ((fibre (proper X) q b).card:ℝ)) (mem_range.mpr (Nat.lt_succ_of_le ha))

theorem peak_nn (X q : ℕ) : 0 ≤ peak X q :=
  (Nat.cast_nonneg _).trans (peak_ge _ _ (Nat.zero_le q))

theorem peak_bound (X q : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    y * peak X q ≤ 2*y^2 + collisions (proper X) q := by
  obtain ⟨a,_,ha⟩ := exists_mem_eq_sup' (s:=range (q+1)) (by exact ⟨0,by simp⟩)
    (fun a => ((fibre (proper X) q a).card:ℝ))
  unfold peak
  rw [ha]
  have hs := one_residue (proper X) q a
  nlinarith [sq_nonneg (((fibre (proper X) q a).card:ℝ) - y - 1/2)]

def cost (k X : ℕ) := 2 + R X * (R X + H k X)
theorem cost_slow (k : ℕ) : Slow (cost k) :=
  (Slow.constant _).plus (R_slow.mul (R_slow.plus (H_slow k)))

theorem peak_total {k X : ℕ} (hk : 2 ≤ k) (hx : 1 ≤ X) :
    root k X * (∑ q ∈ moduli X k, peak X q) ≤ X * cost k X := by
  let u := root k X
  have hu : 1 ≤ u := root_ge hx k
  have hp := zero_lt_one.trans_le hu
  have h₁ := sum_le_sum (s := moduli X k) fun q _ =>
    peak_bound X q (one_le_pow₀ hu (n:=3))
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
  have h₂ := proper_total (moduli X k) hx (one_le_pow₀ hu (n:=2)) (root_half hk X)
  have hq : ((moduli X k).card:ℝ) * (2*(u^3)^2) ≤ 2*X*u^2 := by
    calc
      _ = ((moduli X k).card:ℝ) * u^4 * (2*u^2) := by ring
      _ ≤ (X:ℝ) * (2*u^2) := mul_le_mul_of_nonneg_right (card_moduli hk X) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [← mul_assoc,show u^2 * root k X = u^3 by rw [pow_succ]; rfl]
  exact h₁.trans ((add_le_add hq h₂).trans_eq (by unfold cost u; ring))

theorem peak_error {k : ℕ} (hk : 2 ≤ k) (D : ℕ) :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ moduli X k, peak X q * logOne X) *
      (Real.log X)^D ≤ X := by
  have hh := (root_rapid hk).mul ((cost_slow k).mul Slow.log)
  filter_upwards [hh D,eventually_ge_atTop 1] with X he hx
  have hp := zero_lt_one.trans_le (root_ge hx k)
  have hl := Real.log_natCast_nonneg X
  have ho := logOne_pos X
  have hm := sum_nonneg (s:=moduli X k) fun q _ => peak_nn X q
  have hs : cost k X * logOne X * logOne X ^ D ≤ root k X := by
    apply (div_le_one hp).mp
    rw [div_eq_inv_mul,← mul_assoc]
    rw [one_div] at he
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg ho.le _)).trans he
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl
    (show Real.log X ≤ logOne X from le_add_of_nonneg_left zero_le_one) D)
    (mul_nonneg hm ho.le)).trans
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (peak_total hk hx) ho.le) (pow_nonneg ho.le _)).trans
  rw [mul_assoc,mul_assoc,mul_comm (root k X)]
  exact mul_le_mul_of_nonneg_left (by rwa [← mul_assoc]) (Nat.cast_nonneg _)

#print axioms peak_error
end EHReflect.Psi
