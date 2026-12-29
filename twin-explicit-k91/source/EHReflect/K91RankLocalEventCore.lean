import EHReflect.K91RankLocalCS
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set
variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
theorem rankPoly_event_aux91 (R : ι→Row Label Pair)
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (r : ℕ) (hr : 0<r) {gamma A P C : ℝ} (hg : 0≤gamma) (hA : 0≤A) (hP : 0≤P)
    (hC : gamma^2*A*P≤C)
    (hprod : ∀ eta>0, ∀ᶠ i in (u:Filter ι),(R i).eval (rankProd91 first last b (r-1))≤A+eta)
    (hpart : ∀ eta>0, ∀ᶠ i in (u:Filter ι),(R i).eval
      (fun w=>rankPartnerGate91 r (1/2^15) broadMixed91 (first w) (last w))≤P+eta)
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),(R i).eval (rankPolyMain91 r gamma)≤Real.sqrt C+eps := by
  let k := fun eta : ℝ => Real.sqrt (gamma^2*(A+eta)*(P+eta))
  have hc : Continuous k := by dsimp [k];fun_prop
  have h0 : k 0≤Real.sqrt C := by simpa [k] using Real.sqrt_le_sqrt hC
  have hlt : k 0<Real.sqrt C+eps := h0.trans_lt (lt_add_of_pos_right _ heps)
  have H := hc.continuousAt.eventually (gt_mem_nhds hlt)
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp H
  let eta := d/2
  have hη : 0<eta := half_pos hd
  have hkt : k eta<Real.sqrt C+eps := hball (show eta∈Metric.ball (0:ℝ) d by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hη];dsimp [eta];linarith)
  filter_upwards [hp,hprod eta hη,hpart eta hη] with i hpi hi hj
  exact (rankPoly_cs91 (R i) hpi r hr hg (by positivity) (by positivity) hi hj).trans hkt.le

#print axioms rankPoly_event_aux91
end EHReflect.Arithmetic.Frozen91
