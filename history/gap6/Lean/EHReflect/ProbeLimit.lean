import EHReflect.PrimeProbes
import EHReflect.PrimeQuad

/-! All fixed numbers of independent prefix coordinates converge to
Lebesgue measure on their unit cube. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Filter Topology Limit MeasureTheory

def stepMean (f : Parts → ℝ) (l : Parts) := ∫ x in (0:ℝ)..1, f (x::l)

theorem step_cont {f : Parts → ℝ} (hf : Continuous f) : Continuous (stepMean f) := by
  have hh : Continuous (Function.uncurry (fun l : Parts => fun x : ℝ => f (x::l))) :=
    hf.comp (List.continuous_cons.comp (continuous_snd.prodMk continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hh 0 1

theorem step_cube {f : Parts → ℝ} (hf : Continuous f) (k : ℕ) :
    (∫ l, f l ∂cube (k+1)) = ∫ l, stepMean f l ∂cube k := by
  rw [(continuous_STest hf (k+1)).cube_swap]
  apply integral_congr_ae
  refine Eventually.of_forall fun l => ?_
  rw [stepMean,intervalIntegral.integral_of_le zero_le_one,unitMeasure,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

theorem probe_limit (he : OrdinaryEH) (k : ℕ) {f : Parts → ℝ} (hf : Continuous f) :
    Tendsto (fun X => probe X k f) atTop (𝓝 (∫ l, f l ∂cube k)) := by
  induction k generalizing f with
  | zero =>
    simp only [cube,integral_dirac,probe,words,sum_singleton,probeWt,seqWt_nil,digits,
      List.map_nil,List.prod_nil,one_mul]
    exact tendsto_const_nhds
  | succ k ih =>
    have ht := ih (step_cont hf)
    let G : Parts → ℝ → ℝ := fun l x => f (x::l)
    have hg : Continuous (Function.uncurry G) :=
      hf.comp (List.continuous_cons.comp (continuous_snd.prodMk continuous_fst))
    rw [step_cube hf,Metric.tendsto_nhds]
    intro ε hε
    have hd := PrimeBand.uniform he hg (compact_box k 0 1) (a:=0) (b:=1)
      le_rfl le_rfl zero_le_one (show 0 < ε/2/(2:ℝ)^k by positivity)
    filter_upwards [window_eventual,hd,Metric.tendsto_nhds.mp ht _ (half_pos hε)] with X hw hh ha
    rw [Real.dist_eq,probe_step hw.log_pos]
    rw [Real.dist_eq] at ha
    have hu : |probe X k (fun l => PrimeBand.integral X 0 1 (G l)) -
        probe X k (stepMean f)| ≤ ε/2 := by
      refine (probe_distance hw.log_pos (B:=ε/2/(2:ℝ)^k) (by positivity)
        (fun l hl hb => hh l ⟨hl.le,hb⟩)).trans ?_
      exact le_of_eq (by field_simp; ring)
    exact (abs_sub_le _ (probe X k (stepMean f)) _).trans_lt
      ((add_lt_add_of_le_of_lt hu ha).trans_eq (add_halves ε))

#print axioms probe_limit
end EHReflect.Arithmetic
