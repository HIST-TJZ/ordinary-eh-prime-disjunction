import EHReflect.MeanMark
import EHReflect.PrimeQuad

/-! Exact normalization of the marked window in the switched row. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset Filter Topology

variable {o : Mode} {X : ℕ} {d : ℝ} {s : Bool}

theorem reverse_set (s : Bool) (hl : 0 < Real.log X)
    (hp : Real.log (pre X)/Real.log X < d) :
    (reverse s d).multipliers X = PrimeBand.cut X d (2*d) := by
  ext p
  rw [multipliers,mem_filter,below_mem,PrimeBand.cut_mem,large_mem]
  constructor
  · rintro ⟨⟨hq,hx⟩,ht⟩
    have hh : Real.log (pre X) < Real.log p :=
      (div_lt_div_iff_of_pos_right hl).mp (hp.trans ht.1)
    have he := (Real.log_lt_log_iff
      (show (0:ℝ)<pre X by exact_mod_cast pre_pos X)
      (show (0:ℝ)<p by exact_mod_cast hq.pos)).mp hh
    exact ⟨⟨hq,hx,by exact_mod_cast he⟩,ht⟩
  · exact fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩

theorem reverse_ratio (s : Bool) (hl : 0 < Real.log X)
    (hp : Real.log (pre X)/Real.log X < d) :
    (reverse s d).ratio X = PrimeBand.integral X d (2*d) (fun x => 1-2*x) / switchWindow d := by
  rw [ratio,reverse_set s hl hp,PrimeBand.integral,sum_div]
  apply sum_congr rfl
  intro p he
  have ht : part (Real.log X) p ∈ Set.Ioc d (2*d) := (PrimeBand.cut_mem.mp he).2
  rw [factorMark,mark,Set.indicator_of_mem ht,primeWt,coord]
  ring

theorem Allowed.ratio_limit (h : o.Allowed) (he : OrdinaryEH) :
    Tendsto o.ratio atTop (𝓝 1) := by
  cases o with
  | direct s =>
    have hh : (direct s).ratio = fun _ => (1:ℝ) := funext (direct_ratio s)
    rw [hh]
    exact tendsto_const_nhds
  | reverse s d =>
    unfold Allowed at h
    have hu := PrimeBand.limit he (g:=fun x => 1-2*x) (by fun_prop)
      h.1.le (show 2*d ≤ 1 by linarith [h.2]) (by linarith [h.1])
    have ht := hu.div_const (switchWindow d)
    rw [switchWindow_eq,div_self (switchWindow_bounds h.1 h.2).1.ne'] at ht
    apply ht.congr'
    filter_upwards [window_eventual,pre_ratio.eventually (gt_mem_nhds h.1)] with X hw hp
    exact (reverse_ratio s hw.log_pos hp).symm

#print axioms Allowed.ratio_limit
end EHReflect.Arithmetic.Mode
