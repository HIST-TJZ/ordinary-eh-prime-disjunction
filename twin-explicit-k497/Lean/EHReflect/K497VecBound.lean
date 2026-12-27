import EHReflect.K497VecTable
noncomputable section
namespace EHReflect.Resolution.K497
open Grid Leibniz Set MeasureTheory
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
def baseF (s : Bool) : ℝ→ℝ := if s then reflect else broad
theorem baseTower (s : Bool) : HasTower (baseF s) := by cases s <;> simp [baseF,broadTower,reflectTower]
theorem vecV_base {s : Bool} {j : ℕ} (hj : j≤38) (h : 1≤j) :
    vecV s 0 (j+1) =
      (if s then (1:ℝ)/2 else 1)*(if s then (8:ℝ) else 2)^j*((3/2:ℝ)*qBound (j+1)+((j:ℝ)+1)*qBound j) := by
  cases s <;> interval_cases j <;> norm_num [vecV,vecNat,vecList,baseVec,qBound,qNat]
theorem base_vec_bound (ht : ∀ n≤39,∀ x,|D n Real.smoothTransition x|≤qBound n)
    (s : Bool) {j : ℕ} (hj : j≤39) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |D j (baseF s) x|≤vecV s 0 j := by
  by_cases h : j≤1
  · cases s <;> interval_cases j
    · norm_num [baseF,vecV,vecNat,vecList,baseVec,profileCap]
      simpa [profileCap] using high_broadD ht (by decide : 0≤39) x hx.1
    · norm_num [baseF,vecV,vecNat,vecList,baseVec,profileCap]
      simpa [profileCap] using high_broadD ht (by decide : 1≤39) x hx.1
    · norm_num [baseF,vecV,vecNat,vecList,baseVec,profileCap]
      simpa [profileCap] using high_reflectD ht (by decide : 0≤39) x hx.1
    · norm_num [baseF,vecV,vecNat,vecList,baseVec,profileCap]
      simpa [profileCap] using high_reflectD ht (by decide : 1≤39) x hx.1
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  have hn : 1≤n := by omega
  have hn' : n≤38 := by omega
  rw [vecV_base hn' hn]
  cases s
  · have hh := high_profile (by norm_num : (0:ℝ)<1/2) ht hn hj x
    simpa [baseF,broad] using hh
  · have hh (y : ℝ) := high_profile (by norm_num : (0:ℝ)<1/8) ht hn hj y
    have h1 : |D (n+1) narrow x|≤(8:ℝ)^n*((3/2:ℝ)*qBound (n+1)+((n:ℝ)+1)*qBound n) := by simpa [narrow] using hh x
    have h2 : |D (n+1) narrow (1-x)|≤(8:ℝ)^n*((3/2:ℝ)*qBound (n+1)+((n:ℝ)+1)*qBound n) := by simpa [narrow] using hh (1-x)
    simp only [baseF,Bool.false_eq_true,if_false,if_true,reflectD_high (show 2≤n+1 by omega)]
    rcases le_total x (1/2:ℝ) with hx'|hx'
    · rw [high_narrow_zero (by omega) (show 1/2≤1-x by linarith),mul_zero,add_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)
    · rw [high_narrow_zero (by omega) hx',zero_add,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)

theorem restN_nextRight (d k : ℕ) (F : ℝ→ℝ) :
    restN d (k+1) F=miss d (restN d k F) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => rw [restN,ih,←restN]
theorem restN_tower {F : ℝ→ℝ} (hF : HasTower F) (d k : ℕ) : HasTower (restN d k F) := by
  induction k with
  | zero => exact hF
  | succ k ih => rw [restN_nextRight];exact miss_tower ih d

theorem rest_vec_bound (ht : ∀ n≤39,∀ x,|D n Real.smoothTransition x|≤qBound n)
    (s : Bool) {k j : ℕ} (hj : j+2*k≤39) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |D j (restN D497 k (baseF s)) x|≤vecV s k j := by
  induction k generalizing j x with
  | zero => exact base_vec_bound ht s (by omega) hx
  | succ k ih =>
    rw [restN_nextRight,vecV_step (by omega)]
    have h := miss_vector (d:=D497) (j:=j) (restN_tower (baseTower s) D497 k)
      (by decide : 0<D497) (by unfold D497;omega) hx
      (fun z hz=>ih (by omega : j+2*k≤39) hz)
      (fun z hz=>ih (by omega : j+1+2*k≤39) hz)
      (fun z hz=>ih (by omega : j+2+2*k≤39) hz)
    norm_num [D497] at h ⊢
    exact h
#print axioms rest_vec_bound
end EHReflect.Resolution.K497
