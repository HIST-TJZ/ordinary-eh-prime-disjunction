import EHReflect.K497TiltTail
import EHReflect.K497FourthActual
import EHReflect.ABudgetHeteroBase
noncomputable section
namespace EHReflect.Resolution.K497Tilt
open Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open K497Integration (b b_pos τ τ_pos)
open ABudget.Interval
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
theorem tilt_all {u : ℝ} (hu : 0<u) (m : ℕ) :
    b*tiltCost m u 1 baseSieve≤2^68/5000 := by
  have hh : Tendsto grid atTop (𝓝 0) := by
    unfold grid
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds hu)).exists
  have hF : Mixed 0 baseSieve := by intro j hj;simpa using ABudget.heteroBase j (by omega)
  have h := good_all n 1 (by norm_num) le_rfl baseSieve hF base_ends m
  have hc := tiltCut (grid_pos n) hn.le (s:=1) le_rfl baseSieve (hF 0 (by decide)).profile m
  have hb := tiltBand_nn (grid_pos n) (v:=u) (s:=1) baseSieve m
  have hle : tiltCost m u 1 baseSieve≤tiltCost m (grid n) 1 baseSieve := by linarith only [hc,hb]
  exact (mul_le_mul_of_nonneg_left hle b_pos.le).trans h

theorem weighted_sum (m : ℕ) :
  (∑ n∈range m,50*((n:ℝ)+1)*natInt n (τ/2) 1 (testFour (sieveProfile b)))≤2^68/b := by
  have h := tilt_all (u:=(τ/2)/b) (by have := τ_pos;have := b_pos;positivity) m
  have hEq : tiltCost m ((τ/2)/b) 1 baseSieve =
      ∑ n∈range m,rankTilt lam n*natInt n (τ/2) 1 (testFour (sieveProfile b)) := by
    unfold tiltCost rankTotal
    rw [mul_div_cancel₀ _ b_pos.ne']
    rfl
  rw [hEq] at h
  have hsum := sum_le_sum (s:=range m) fun n _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rankWeight n) (by norm_num : 0≤(50:ℝ)))
      (natInt_pos (half_pos τ_pos) n 1 (testFour_nn (sieveProfile b)))
  apply (le_div_iff₀ b_pos).mpr
  refine (mul_le_mul_of_nonneg_right hsum b_pos.le).trans ?_
  have he : (∑ n∈range m,50*(100*rankTilt lam n)*natInt n (τ/2) 1 (testFour (sieveProfile b)))*b =
      5000*(b*∑ n∈range m,rankTilt lam n*natInt n (τ/2) 1 (testFour (sieveProfile b))) := by
    rw [mul_sum,mul_sum]
    rw [sum_mul]
    apply sum_congr rfl
    intro n hn
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤5000)]

#print axioms weighted_sum
end EHReflect.Resolution.K497Tilt
namespace EHReflect.Resolution.K497Integration
open Filter Topology Limit Arithmetic Short
variable {v : Ultrafilter ℕ} {S : ℕ→ℕ}
theorem fourthClosed (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ),GoodBase (S i)) (s : Bool) :
    ∀ᶠ i in (v:Filter ℕ),((board (S i)).front s).eval (Thin.earned b τ (τ/400)) ≤ 2^95/b+2 :=
  fourthActual he hS hX s (K497Tilt.weighted_sum _)
#print axioms fourthClosed
end EHReflect.Resolution.K497Integration
