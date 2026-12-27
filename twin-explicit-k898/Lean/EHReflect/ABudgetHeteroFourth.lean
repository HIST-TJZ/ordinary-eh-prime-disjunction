import EHReflect.ABudgetHeteroBase
import EHReflect.ABudgetHeteroTail
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open ABudget.Interval
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem band_nn {f u v s : ℝ} {F : ℝ → ℝ} (hf : 0<f) (hu : 0<u) (m : ℕ) : 0≤band m u v f s F := by
  unfold band bandTotal rankTotal
  apply sum_nonneg
  intro n hn
  rw [one_mul]
  exact natInt_pos (mul_pos hf hu) _ _ (indicator_nonneg (fun _ _ => testFour_nn _ _) )

theorem heteroFifth {f : ℝ} (hf : 0<f) (hf8 : f≤1/8) {u s : ℝ} (hu : 0<u) (_hu' : u≤1)
    (hs : 3/4≤s) (hs' : s≤1) {F : ℝ → ℝ} (hF : Mixed 0 F) (he : Ends F) (m : ℕ) :
    cost m u f s F ≤ (2^82:ℝ)*(1/f) := by
  have hh : Tendsto grid atTop (𝓝 0) := by
    change Tendsto (fun n => grid n) atTop (𝓝 0)
    simp_rw [grid_eq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds hu)).exists
  have h := good_all hf hf8 n s (by norm_num; linarith) hs' F hF he m
  have hcut := cut (grid_pos n) hn.le hf hs' (hF 0 (by decide)).profile m
  have hb := band_nn hf (grid_pos n) (v:=u) (s:=s) (F:=F) m
  rw [← div_eq_mul_one_div]
  apply (le_div_iff₀ hf).mpr
  exact (mul_le_mul_of_nonneg_right (show cost m u f s F≤cost m (grid n) f s F by linarith only [hcut,hb]) hf.le).trans (by simpa [mul_comm] using h)

end EHReflect.Resolution.Support
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open Support

theorem heteroFourthSum {f τ : ℝ} (hf : 0<f) (hf8 : f≤1/8) (hτ : 0<τ) (ht : τ≤f) (d : ℕ) :
    (∑ n∈range d, natInt n (τ/2) 1 (testFour (sieveProfile f))) ≤ (2^82:ℝ)*(1/f) := by
  have h := heteroFifth hf hf8 (u:=(τ/2)/f) (by positivity)
    ((div_le_one hf).mpr (by linarith only [hτ,ht])) (s:=1) (by norm_num) le_rfl mixedBase base_ends d
  simpa only [Support.cost,rankTotal,mul_div_cancel₀ _ hf.ne',one_mul] using h

#print axioms heteroFourthSum
end EHReflect.Resolution.ABudget
