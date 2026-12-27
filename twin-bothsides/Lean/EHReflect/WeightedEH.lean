import EHReflect.DivisorBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Ordinary EH pays every fixed power of the divisor multiplicity, with the same fixed level.
The residue class can be chosen separately for each modulus and endpoint.
-/
noncomputable section
namespace EHReflect
open Finset Filter
open scoped Topology

theorem progression_card (X q a : ℕ) :
    ((range (X+1)).filter fun p => p.Prime ∧ p%q=a).card ≤ X/q + 1 := by
  rw [← card_range (X/q + 1)]
  apply card_le_card_of_injOn (fun p => p/q)
  · intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1))))
  · intro p hp r hr he
    have hp' : p%q = a := (mem_filter.mp hp).2.2
    have hr' : r%q = a := (mem_filter.mp hr).2.2
    change p/q = r/q at he
    calc
      p = p%q + q*(p/q) := (Nat.mod_add_div _ _).symm
      _ = r%q + q*(r/q) := by rw [hp',hr',he]
      _ = r := Nat.mod_add_div _ _

theorem thetaAP_nn (X q a : ℕ) : 0 ≤ thetaAP X q a := by
  unfold thetaAP
  apply sum_nonneg
  intro p hp
  split
  · exact Real.log_natCast_nonneg p
  · exact le_rfl

theorem thetaAP_bound {X q : ℕ} (hq : q ∈ Icc 1 X) (a : ℕ) :
    thetaAP X q a ≤ 2*(X:ℝ)/q * Real.log X := by
  have hq₁ : 0 < q := (mem_Icc.mp hq).1
  have hq₂ : q ≤ X := (mem_Icc.mp hq).2
  have hcard : ((((range (X+1)).filter fun p => p.Prime ∧ p%q=a).card:ℕ):ℝ) ≤ 2*(X:ℝ)/q := by
    apply (le_div_iff₀ (by exact_mod_cast hq₁ : (0:ℝ) < q)).mpr
    have h : ((range (X+1)).filter fun p => p.Prime ∧ p%q=a).card*q ≤ 2*X := by
      apply (Nat.mul_le_mul_right q (progression_card X q a)).trans
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self X q
      omega
    exact_mod_cast h
  rw [thetaAP, ← sum_filter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (Real.log_natCast_nonneg _))
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
  exact Real.log_le_log (by exact_mod_cast hp₂.1.pos)
    (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hp₁))

theorem maxErr_trivial {X q : ℕ} (hq : q ∈ Icc 1 X) :
    maxErr X q ≤ 3*(X:ℝ)*logOne X*(tau q / q) := by
  have hp : 0 < q := (mem_Icc.mp hq).1
  have ht := tau_ge hp.ne'
  have hl := logOne_ge X
  have h₀ : 0 ≤ (X:ℝ)/q := by positivity
  have h₁ : (X:ℝ) / q * tau q ≤ X / (q:ℝ) * logOne X * tau q := by
    have htt := tau_nn q
    gcongr
    exact le_mul_of_one_le_right h₀ hl
  have h₂ : (X:ℝ) / (q.totient:ℝ) ≤ X / (q:ℝ) * tau q := by
    have hp' : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hp
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hp' (by positivity),mul_assoc, mul_comm (tau q)]
    exact mul_le_mul_of_nonneg_left (phi_mul_tau q) (by positivity)
  have h₃ : 2*(X:ℝ)/q * Real.log X ≤ 2*(X/(q:ℝ)*logOne X*tau q) := by
    rw [mul_div_assoc, mul_assoc]
    have hl' : Real.log X ≤ logOne X := by unfold logOne; linarith
    have hnn := Real.log_natCast_nonneg X
    have hle := mul_le_mul_of_nonneg_left hl' h₀
    exact mul_le_mul_of_nonneg_left (hle.trans
      (le_mul_of_one_le_right (by exact mul_nonneg h₀ (by linarith)) ht)) (by norm_num)
  have hpos : 0 ≤ 3*(X:ℝ)*logOne X*(tau q / q) := by
    have hnn := tau_nn q
    have hl₀ := zero_le_one.trans hl
    positivity
  unfold maxErr
  apply Finset.sup'_le
  intro a ha
  dsimp
  split
  · unfold err
    split
    · have hθ := thetaAP_bound hq a
      have hθ₀ := thetaAP_nn X q a
      have h₄ : 3*(X:ℝ)*logOne X*(tau q / q) = 3*(X/(q:ℝ)*logOne X*tau q) := by ring
      have h₅ : 0 ≤ (X:ℝ)/q.totient := by positivity
      rw [h₄, abs_sub_le_iff]
      constructor <;> linarith only [hθ,hθ₀,h₁,h₂,h₃,h₅]
    · exact hpos
  · exact hpos

def weightedError (X k j : ℕ) : ℝ :=
  ∑ q ∈ moduli X k, tau q ^ j * maxErr X q

theorem weightedError_nn (X k j : ℕ) : 0 ≤ weightedError X k j :=
  sum_nonneg fun q _ => mul_nonneg (pow_nonneg (tau_nn q) _) (maxErr_nonneg _ _)

theorem trivial_weighted (X k j : ℕ) :
    weightedError X k j ≤ 3*X*logOne X^(2^(j+1)+1) := by
  have h₀ : 0 ≤ logOne X := zero_le_one.trans (logOne_ge X)
  have hm := harmonicMoment_le (j+1) X
  have hsub : moduli X k ⊆ Icc 1 X := filter_subset _ _
  have hi : (∑ q ∈ moduli X k, tau q^(j+1)/(q:ℝ)) ≤ harmonicMoment (j+1) X :=
    sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ =>
      div_nonneg (pow_nonneg (tau_nn _) _) (by positivity))
  rw [pow_succ, ← mul_assoc, mul_right_comm (3 * (X:ℝ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi.trans hm)
    (show 0 ≤ 3*X*logOne X by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  apply (mul_le_mul_of_nonneg_left (maxErr_trivial (hsub hq)) (pow_nonneg (tau_nn q) j)).trans
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem weighted_cauchy (X k j : ℕ) :
    weightedError X k j ^ 2 ≤
      (∑ q ∈ moduli X k, maxErr X q) * weightedError X k (j*2) := by
  have h := sum_mul_sq_le_sq_mul_sq (moduli X k)
    (fun q => √(maxErr X q)) (fun q => tau q^j * √(maxErr X q))
  have h₂ (q : ℕ) : √(maxErr X q) * (tau q^j * √(maxErr X q)) = tau q^j * maxErr X q := by
    rw [← mul_assoc,mul_comm _ (tau q^j),mul_assoc,Real.mul_self_sqrt (maxErr_nonneg X q)]
  have h₃ (q : ℕ) : (tau q^j * √(maxErr X q))^2 = tau q^(j*2) * maxErr X q := by
    rw [mul_pow, Real.sq_sqrt (maxErr_nonneg X q), pow_mul]
  simp only [h₂,h₃, Real.sq_sqrt (maxErr_nonneg X _)] at h
  exact h

theorem eventually_log_one : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log X :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)

theorem EHAt.divisor_weighted {k : ℕ} (eh : EHAt k) (j D : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop,
      weightedError X k j * (Real.log X)^D ≤ B * X := by
  let m := 2^(j*2+1)+1
  obtain ⟨C,hC,hEH⟩ := eh (m+D*2)
  refine ⟨√(3*2^m*C),by positivity,?_⟩
  filter_upwards [eventually_log_one,hEH] with X hx heh
  have hx₀ : 0 ≤ Real.log X := by linarith
  have hl : logOne X ^ m ≤ (2*Real.log X)^m :=
    pow_le_pow_left₀ (zero_le_one.trans (logOne_ge X)) (by unfold logOne; linarith) _
  have ht : weightedError X k (j*2) ≤ 3*X*(2*Real.log X)^m :=
    (trivial_weighted _ _ _).trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hpos : 0 ≤ ∑ q ∈ moduli X k, maxErr X q := sum_nonneg fun _ _ => maxErr_nonneg _ _
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (3:ℝ)*2^m*C)]
  refine (mul_le_mul_of_nonneg_right ((weighted_cauchy X k j).trans
    (mul_le_mul_of_nonneg_left ht hpos)) (by positivity : 0 ≤ ((Real.log X)^D)^2)).trans ?_
  calc
    _ = (3*(X:ℝ)*2^m)*((∑ q ∈ moduli X k, maxErr X q)*(Real.log X)^(m+D*2)) := by
      rw [pow_add (Real.log X) m (D*2),pow_mul (Real.log X) D 2,mul_pow (2:ℝ) (Real.log X) m]
      ring
    _ ≤ (3*(X:ℝ)*2^m)*(C*X) := mul_le_mul_of_nonneg_left heh (by positivity)
    _ = _ := by ring

#print axioms maxErr_trivial
#print axioms weighted_cauchy
#print axioms EHAt.divisor_weighted
end EHReflect
