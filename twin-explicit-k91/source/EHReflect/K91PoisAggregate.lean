import EHReflect.K91DPAll
import EHReflect.K91PoisNumeric
import EHReflect.K91SharpTail184
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Filter Topology
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000

def hBound91 (k : ℕ) (p : Bool) : ℝ :=
  if k≤184 then (hScaled91 k p:ℝ)/scaleInt91 else (23/20)*(k:ℝ)^2

theorem hBound_nn91 (k : ℕ) (p : Bool) : 0≤hBound91 k p := by
  unfold hBound91
  split
  · exact div_nonneg (hScaled_nn91 _ ‹_› _) (by norm_num [scaleInt91])
  · positivity

theorem poisAggregateCap91 (K m : ℕ) (p : Bool) (hm : m=2∨m=3) :
    ∑ j∈range K, Real.exp (-130)*pois91 j*((j:ℝ)+1)^m*hBound91 (j+1) p ≤ finalCap91 p m := by
  let g : ℕ→ℝ := fun j => Real.exp (-130)*pois91 j*((j:ℝ)+1)^m*hBound91 (j+1) p
  have gnn : ∀ j,0≤g j := fun j=>mul_nonneg (mul_nonneg
    (mul_nonneg (Real.exp_pos _).le (pois_nn91 _)) (by positivity)) (hBound_nn91 _ _)
  have hfront : (∑ j∈range 184,g j) ≤
      (∑ j∈range 184,(poisScaled91 j:ℝ)*(j+1:ℕ)^m*hScaled91 (j+1) p)/(2^260*scaleInt91) := by
    rw [sum_div]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    unfold g hBound91
    rw [if_pos (by omega : j+1≤184)]
    have H := poisScaledUpper91 j (by omega)
    have hnn : 0≤(hScaled91 (j+1) p:ℝ)/scaleInt91 := by
      exact div_nonneg (hScaled_nn91 _ (by omega) _) (by norm_num [scaleInt91])
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (show 0≤((j:ℝ)+1)^m by positivity)) hnn).trans_eq ?_
    push_cast
    field_simp <;> ring
  have htail (n : ℕ) : (∑ j∈range n,g (184+j)) ≤
      (23/5)*((poisScaled91 184:ℝ)/2^260)*(185:ℝ)^(m+2) := by
    have he (j : ℕ) : g (184+j)=(23/20)*Real.exp (-130)*poisPow91 (184+j) (m+2) := by
      unfold g hBound91 poisPow91
      rw [if_neg (by omega : ¬184+j+1≤184),pow_add]
      push_cast
      ring
    simp only [he,← mul_sum]
    refine (mul_le_mul_of_nonneg_left (poisTailSum184 n (m+2) (by omega))
      (show 0≤(23/20:ℝ)*Real.exp (-130) by positivity)).trans ?_
    have h := poisScaledUpper91 184 (by norm_num)
    unfold poisPow91
    norm_num only [Nat.cast_ofNat]
    calc
      _ = (23/5)*((Real.exp (-130))*pois91 184)*(185:ℝ)^(m+2) := by ring
      _ ≤ _ := by gcongr; norm_num at h ⊢; exact h
  have hnum : (∑ j∈range 184,(poisScaled91 j:ℝ)*(j+1:ℕ)^m*hScaled91 (j+1) p)/(2^260*scaleInt91) +
      (23/5)*((poisScaled91 184:ℝ)/2^260)*(185:ℝ)^(m+2) ≤ finalCap91 p m := by
    have hc : 5*(∑ j∈range 184,(poisScaled91 j:ℤ)*(j+1:ℕ)^m*hScaled91 (j+1) p) +
        23*(poisScaled91 184:ℤ)*185^(m+2)*scaleInt91 ≤
        5*(finalCap91 p m:ℤ)*2^260*scaleInt91 := by
      rcases hm with rfl|rfl
      · exact totalNumericCheck91 p ⟨0,by norm_num⟩
      · exact totalNumericCheck91 p ⟨1,by norm_num⟩
    have hc' : 5*(∑ j∈range 184,(poisScaled91 j:ℝ)*(j+1:ℕ)^m*hScaled91 (j+1) p) +
        23*(poisScaled91 184:ℝ)*185^(m+2)*scaleInt91 ≤
        5*(finalCap91 p m:ℝ)*2^260*scaleInt91 := by exact_mod_cast hc
    let X : ℝ := ∑ j∈range 184,(poisScaled91 j:ℝ)*(j+1:ℕ)^m*hScaled91 (j+1) p
    let Y : ℝ := (poisScaled91 184:ℝ)*185^(m+2)
    have hs : 0<(scaleInt91:ℝ) := by norm_num [scaleInt91]
    change X/(2^260*scaleInt91)+(23/5)*((poisScaled91 184:ℝ)/2^260)*(185:ℝ)^(m+2) ≤ finalCap91 p m
    have he : (23/5)*((poisScaled91 184:ℝ)/2^260)*(185:ℝ)^(m+2)=23*Y/(5*2^260) := by unfold Y; ring
    rw [he]
    apply le_of_mul_le_mul_left _ (show 0<(5:ℝ)*2^260*scaleInt91 by positivity)
    calc
      _ = 5*X+23*Y*scaleInt91 := by field_simp <;> ring
      _ ≤ _ := by simpa only [X,Y,mul_assoc,mul_comm,mul_left_comm] using hc'

  by_cases hK : K≤184
  · refine (sum_le_sum_of_subset_of_nonneg (range_mono hK) (fun j _ _=>gnn j)).trans ?_
    exact hfront.trans (by linarith only [hnum,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤23/5) (by positivity : 0≤(poisScaled91 184:ℝ)/2^260)) (by positivity : 0≤(185:ℝ)^(m+2))])
  · rw [show K=184+(K-184) by omega,sum_range_add]
    exact (add_le_add hfront (htail _)).trans hnum

#print axioms poisAggregateCap91
end EHReflect.Moments.Coupled
