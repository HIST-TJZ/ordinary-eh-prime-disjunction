import EHReflect.K91TailBound
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Filter Topology

def pois91 (j : ℕ) : ℝ := (130:ℝ)^j/j.factorial
def poisPow91 (j m : ℕ) : ℝ := pois91 j*((j:ℝ)+1)^m

theorem pois_nn91 (j : ℕ) : 0≤pois91 j := by unfold pois91; positivity
theorem poisPow_nn91 (j m : ℕ) : 0≤poisPow91 j m := by unfold poisPow91; exact mul_nonneg (pois_nn91 j) (by positivity)

theorem pois_step91 (j : ℕ) : pois91 (j+1)=pois91 j*130/((j:ℝ)+1) := by
  unfold pois91
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  ring

theorem poisRatio91 (j m : ℕ) (hj : 260≤j) (hm : m≤5) :
    poisPow91 (j+1) m ≤ (3/5)*poisPow91 j m := by
  have hJ : (261:ℝ)≤(j:ℝ)+1 := by exact_mod_cast (by omega : 261≤j+1)
  have hJpos : 0<(j:ℝ)+1 := by positivity
  have hr : ((j:ℝ)+2)/((j:ℝ)+1) ≤ 262/261 := by
    apply (div_le_iff₀ hJpos).mpr
    linarith
  have h1 : 130/((j:ℝ)+1) ≤ 130/261 := by exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hJ
  have h2 : (((j:ℝ)+2)/((j:ℝ)+1))^m ≤ (262/261:ℝ)^5 :=
    (pow_le_pow_left₀ (by positivity) hr _).trans (pow_le_pow_right₀ (by norm_num) hm)
  have h3 := mul_le_mul h1 h2 (by positivity) (by norm_num)
  have h4 : (130/261:ℝ)*(262/261)^5 < 3/5 := by norm_num
  have h5 := mul_le_mul_of_nonneg_left (h3.trans h4.le) (poisPow_nn91 j m)
  unfold poisPow91 at h5 ⊢
  rw [pois_step91,Nat.cast_add,Nat.cast_one]
  have he : 130/((j:ℝ)+1) * (((j:ℝ)+2)/((j:ℝ)+1))^m *
       (pois91 j*((j:ℝ)+1)^m) =
       pois91 j*130/((j:ℝ)+1)*((j:ℝ)+1+1)^m := by
    rw [div_pow]
    field_simp
    ring
  rw [mul_comm (pois91 j*((j:ℝ)+1)^m),he,mul_comm (pois91 j*((j:ℝ)+1)^m)] at h5
  exact h5

theorem poisTailPoint91 (n m : ℕ) (hm : m≤5) :
    poisPow91 (260+n) m ≤ (3/5:ℝ)^n * poisPow91 260 m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 260+(n+1)=260+n+1 by omega,pow_succ]
    refine (poisRatio91 (260+n) m (by omega) hm).trans ?_
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring)

theorem poisTailSum91 (K m : ℕ) (hm : m≤5) :
    (∑ j∈range K,poisPow91 (260+j) m) ≤ (5/2)*poisPow91 260 m := by
  refine (sum_le_sum (fun j hj=>poisTailPoint91 j m hm)).trans ?_
  rw [← sum_mul]
  have h : (∑ j∈range K,(3/5:ℝ)^j) ≤ 5/2 := by
    have hs : (3/5:ℝ)≠1 := by norm_num
    have hh := geom_sum_mul (3/5:ℝ) K
    norm_num at hh
    have hp : 0≤(3/5:ℝ)^K := by positivity
    linarith only [hh,hp]
  exact mul_le_mul_of_nonneg_right h (poisPow_nn91 _ _)

#print axioms poisTailSum91
end EHReflect.Moments.Coupled
