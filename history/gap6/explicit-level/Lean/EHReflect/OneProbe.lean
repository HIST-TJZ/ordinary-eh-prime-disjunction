import EHReflect.LevelPrimeQuadrature

/-! Cubature and the moving-window normalization at a fixed level. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Filter Topology Limit MeasureTheory

theorem probe_limit_at_level {L : ℕ} (he : EHAt L) (k : ℕ) {f : Parts → ℝ} (hf : Continuous f) :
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
    have hd := PrimeBand.uniform_at_level he hg (compact_box k 0 1) (a:=0) (b:=1)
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

#print axioms probe_limit_at_level
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic
open Short MeasureTheory Filter Topology Limit Moments
variable {f : Parts → ℝ}

theorem top_limit_at_level {L : ℕ} (he : EHAt L) (k : ℕ) (hf : Continuous f) (h₀ : OnFace f) :
    Tendsto (fun X => probe X k (fun l => f (topUp l))) atTop
      (𝓝 (∫ l, f l ∂simplex k 1)) := by
  rw [← top_integral k hf h₀]
  exact probe_limit_at_level he k (hf.comp topUp_cont)

#print axioms top_limit_at_level
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology MeasureTheory
variable {X k : ℕ} {f g : Parts → ℝ} {C b δ η : ℝ} {o : Mode}

theorem top_plus_limit_at_level {L : ℕ} (he : EHAt L) (k : ℕ) (hc : Continuous g) (hh : OnFace g)
    (η : ℝ) :
    Tendsto (fun X => probe X k (fun x => g (topUp x)+η)) atTop
      (𝓝 ((∫ t, g t ∂simplex k 1) + η)) := by
  have hi := (continuous_STest (hc.comp topUp_cont) k).cube_integrable
  have ht := probe_limit_at_level he k ((hc.comp topUp_cont).add (continuous_const (y:=η)))
  rw [integral_add hi (integrable_const _),integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at ht
  rw [← top_integral k hc hh]
  exact ht

#print axioms top_plus_limit_at_level
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic.Mode
open Short Finset Filter Topology
variable {o : Mode} {X : ℕ} {d : ℝ} {s : Bool}

theorem Allowed.ratio_limit_at_level (h : o.Allowed) {L : ℕ} (he : EHAt L) :
    Tendsto o.ratio atTop (𝓝 1) := by
  cases o with
  | direct s =>
    have hh : (direct s).ratio = fun _ => (1:ℝ) := funext (direct_ratio s)
    rw [hh]
    exact tendsto_const_nhds
  | reverse s d =>
    unfold Allowed at h
    have hu := PrimeBand.limit_at_level he (g:=fun x => 1-2*x) (by fun_prop)
      h.1.le (show 2*d ≤ 1 by linarith [h.2]) (by linarith [h.1])
    have ht := hu.div_const (switchWindow d)
    rw [switchWindow_eq,div_self (switchWindow_bounds h.1 h.2).1.ne'] at ht
    apply ht.congr'
    filter_upwards [window_eventual,pre_ratio.eventually (gt_mem_nhds h.1)] with X hw hp
    exact (reverse_ratio s hw.log_pos hp).symm

#print axioms Allowed.ratio_limit_at_level
end EHReflect.Arithmetic.Mode
