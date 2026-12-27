import EHReflect.K91Drift
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

def q91 (i : ℕ) : ℝ := if i=0 then 0 else 1-(2:ℝ)^(1:ℤ)/(2:ℝ)^i

def ap91 (k : ℕ) (p : Bool) : ℝ :=
  if k=0 then if p then 0 else 1 else if k=1 then 0
  else 1/8 + (if p then -1 else 1)*((1:ℝ)-k)/(2:ℝ)^(k+1)

def step91 (k : ℕ) (p : Bool) (i : ℕ) : ℝ :=
  q91 i * ap91 (k-i) (!p) / ((k:ℝ)*ap91 k p)

theorem q91_nn (i : ℕ) : 0 ≤ q91 i := by
  unfold q91
  split
  · norm_num
  · have hi : 1 ≤ i := by omega
    have h : (2:ℝ)≤2^i := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1≤(2:ℝ) by norm_num) hi
    norm_num
    exact (div_le_one (by positivity)).mpr h

theorem parity_power91 (k : ℕ) (hk : 2≤k) : (k:ℝ)-1 ≤ (2:ℝ)^(k-2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=1
    · subst k; norm_num
    · have h' : 2≤k := by omega
      have hh := ih h'
      have e : k+1-2=k-2+1 := by omega
      rw [e,pow_succ]
      push_cast
      have h2 : (2:ℝ) ≤ k := by exact_mod_cast h'
      linarith only [hh,h2]

theorem ap91_nn (k : ℕ) (p : Bool) : 0 ≤ ap91 k p := by
  unfold ap91
  split
  · split <;> norm_num
  · split
    · norm_num
    · have hk : 2≤k := by omega
      have h := parity_power91 k hk
      have he : (2:ℝ)^(k+1)=8*(2:ℝ)^(k-2) := by
        rw [show k+1=k-2+3 by omega,pow_add]
        ring
      rw [he]
      cases p <;> simp
      · have hh := (div_le_iff₀ (show 0 < 8*(2:ℝ)^(k-2) by positivity)).mpr
          (by nlinarith only [h] : (k:ℝ)-1 ≤ (1/8)*(8*(2:ℝ)^(k-2)))
        have h3 : ((1:ℝ)-k)/(8*(2:ℝ)^(k-2)) = -(((k:ℝ)-1)/(8*(2:ℝ)^(k-2))) := by ring
        rw [h3]
        linarith only [hh]
      · have h' : (1:ℝ)≤k := by exact_mod_cast (by omega : 1≤k)
        exact add_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity))

theorem step91_nn (k i : ℕ) (p : Bool) : 0 ≤ step91 k p i :=
  div_nonneg (mul_nonneg (q91_nn _) (ap91_nn _ _)) (mul_nonneg (by positivity) (ap91_nn _ _))

#print axioms step91_nn
end EHReflect.Moments.Coupled
