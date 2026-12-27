import EHReflect.K91BandLimit
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments

def firstBand91 (d : ℝ) : Set Parts := {t | firstVal t∈Ioc d (2*d)}
def bandTest91 (d : ℝ) : Parts→ℝ := (firstBand91 d).indicator (fun _=>1)

theorem firstBand_meas91 (d : ℝ) : MeasurableSet (firstBand91 d) :=
  measurableSet_Ioc.preimage firstVal_cont.measurable

theorem band_test91 (d : ℝ) : STest 3 (bandTest91 d) :=
  (STest.const _ _).indicator (firstBand_meas91 d)

theorem band_step91 {d : ℝ} (hd : 0≤d) (t : Parts) :
    bandTest91 d t=stepAt d t-stepAt (2*d) t := by
  have h : d≤2*d := by linarith
  unfold bandTest91 stepAt firstBand91
  by_cases h1 : d<firstVal t <;> by_cases h2 : 2*d<firstVal t
  · rw [if_pos h1,if_pos h2,sub_self]
    exact indicator_of_not_mem (fun h=>not_le_of_gt h2 h.2) _
  · rw [if_pos h1,if_neg h2,sub_zero]
    exact indicator_of_mem (s:={t : Parts | firstVal t ∈ Ioc d (2*d)}) (show firstVal t ∈ Ioc d (2*d) from ⟨h1,le_of_not_gt h2⟩) _
  · exact False.elim (h1 (h.trans_lt h2))
  · rw [if_neg h1,if_neg h2,sub_self]
    exact indicator_of_not_mem (fun h=>h1 h.1) _

theorem band_dual91 {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    {d : ℝ} (hd : 0<d) (hu : 2*d≤1) :
    dual 2 a (bandTest91 d)=Resolution.ABudget.branchBand91 a d := by
  rw [Resolution.ABudget.branchBand_eq91 ha hd hu]
  let f := fun t=>a t*bandTest91 d t
  have hf : STest 3 f := (ha 3).mul (band_test91 d)
  have hr := bring_ok (show 2≤2 by decide) 1 zero_le_one le_rfl f hf
  unfold dual
  change (∫ t,f t ∂simplex 2 1)=_
  rw [←hr]
  apply integral_congr_ae
  filter_upwards [simplex_box 2 (s:=1) le_rfl] with t ht
  unfold f bandTest91
  have hperm := bring_perm (show 2<t.length by rw [ht.1];decide)
  have h1 := hs _ _ hperm
  rw [h1]
  have hmem : bring 2 t∈firstBand91 d ↔ t∈Resolution.ABudget.bandThird91 d := by
    simp [firstBand91,Resolution.ABudget.bandThird91,bring,firstVal]
  by_cases hm : t∈Resolution.ABudget.bandThird91 d
  · rw [indicator_of_mem (hmem.mpr hm),indicator_of_mem hm,mul_one]
  · rw [indicator_of_not_mem (fun h=>hm (hmem.mp h)),indicator_of_not_mem hm,mul_zero]

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Parts}
theorem realizes_band91 {a : Parts→ℝ} (h : Realizes u R 2 a) (ha : AllTests a)
    (hs : SymmetricTest a) (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    {d : ℝ} (hd : 0<d) (hu : 2*d≤1) :
    Tendsto (fun i=>(R i).eval (bandTest91 d)) u (𝓝 (Resolution.ABudget.branchBand91 a d)) := by
  have h1 := edge91 (f:=fun _=>1) h (ha 3) hp continuous_const (fun _=>zero_le_one) d
  have h2 := edge91 (f:=fun _=>1) h (ha 3) hp continuous_const (fun _=>zero_le_one) (2*d)
  simp only [one_mul] at h1 h2
  have he : dual 2 a (bandTest91 d)=dual 2 a (stepAt d)-dual 2 a (stepAt (2*d)) := by
    unfold dual
    simp_rw [band_step91 hd.le,mul_sub]
    exact integral_sub (((ha 3).mul (step_test d 3)).integrable le_rfl)
      (((ha 3).mul (step_test (2*d) 3)).integrable le_rfl)
  rw [←band_dual91 ha hs hd hu,he]
  exact ((h1.sub h2)).congr (fun i=>by
    rw [←eval_sub]
    apply congrArg
    funext t
    exact (band_step91 hd.le t).symm)

#print axioms band_dual91
#print axioms realizes_band91
end EHReflect.Limit
