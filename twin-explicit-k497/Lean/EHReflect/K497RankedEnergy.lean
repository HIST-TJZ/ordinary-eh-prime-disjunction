import EHReflect.K497EnergyClosed
import EHReflect.K497PartnerRows
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius

-- Exact weighted-reference reduction; interval energy is an explicit analytic input.
theorem ranked_of_integral {F : ℝ→ℝ} (hf : Regular F) {u : ℝ} (hu : 0<u) (m : ℕ)
    {H : ℝ→ℝ} (hH : IntervalIntegrable H volume 0 1)
    (hbound : ∀ x∈Ioo (0:ℝ) 1, 0≤H x ∧ EHReflect.energy (1-x) (stepDiff (deriv F) x)/x≤H x) :
    rankedRef (m+1) u 1 F≤(F 0-F 1)^2+(∫ x in (0:ℝ)..1,H x) := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hf.smooth
  have hg : Continuous (deriv F) := hc.continuous
  have hprof := hf.cost.profile
  have hbase : natInt 0 u 1 (rankSq F)≤(F 0-F 1)^2 := by
    have ha := natInt_atom (u:=u) (s:=1) (by norm_num) (rankSq F)
    rw [one_mul,rankSq,Q_single] at ha
    rw [ha]
    unfold sieveGate
    split
    · exact le_rfl
    · exact sq_nonneg _
  let T := fun x=>densityAtom u x * refSq m u (1-x) (stepDiff F x)
  have hTi : IntervalIntegrable T volume 0 1 := rankedRef_int hu hprof m
  have hp (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : T x≤H x := by
    have hstep := refSq_bound hu (sub_pos.mpr hx.2) (by linarith [hx.1]) (hprof.step hx.1.le)
      (stepDiff_deriv (fun y => (hd y).hasDerivAt) x) (stepDiff_continuous hg x) m
    unfold T densityAtom sieveGate
    split
    · exact (by simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hx.1.le) : _≤EHReflect.energy (1-x) (stepDiff (deriv F) x)/x).trans (hbound x hx).2
    · simpa using (hbound x hx).1
  rw [rankedRef_eq hu hprof m]
  exact add_le_add hbase (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hTi hH hp)

#print axioms ranked_of_integral
end EHReflect.Resolution.K497
