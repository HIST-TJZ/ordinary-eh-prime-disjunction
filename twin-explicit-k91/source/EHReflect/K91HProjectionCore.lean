import EHReflect.K91HPoint
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Finset Limit Moments Set
abbrev hD91 : ℝ := 1/2^39

theorem h_projection_core91 {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
    (hU : UpperRanks u R last first hWidth91 (2*hD91) 17)
    (hP : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (hU1 : unitRows u R last) (hU0 : unitRows u R first)
    {F F' : ℝ→ℝ} (hF : ProfileTest F) (hc : Continuous F)
    (hdF : ∀ x,HasDerivAt F (F' x) x) (hc' : Continuous F') {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),(R i).eval (hRaw91 F)≤(17/hWidth91)*energy 1 F'+eps := by
  have hb : 0<hWidth91 := by norm_num [hWidth91,hRho91]
  have hb' : hWidth91≤1 := by norm_num [hWidth91,hRho91]
  have hu : UpperRanks u R last first hWidth91
      (hWidth91+2*hD91-hWidth91) ((17/hWidth91)*hWidth91) := by
    rw [show hWidth91+2*hD91-hWidth91=2*hD91 by ring,div_mul_cancel₀ _ hb.ne']
    exact hU
  have hr : ∀ n<hRanks91,50*(hWidth91+2*hD91)*Four.rankFactor n≤1 := by
    intro n hn
    have hq : Four.rankFactor n≤1085 := by rw [Four.rankFactor];exact_mod_cast (Nat.succ_le_of_lt hn)
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans (by norm_num [hWidth91,hRho91,hD91])
  have hv : 0<hRho91/2 := by norm_num [hRho91]
  have H := limited_all91 hu hU1 hP reverseFacing hb hb' (by positivity)
    (by positivity : 0≤17/hWidth91) hv (by norm_num [hRho91]) hRanks91 hr
    ((Q_cont hc).pow 2) (fun l=>sq_nonneg _) heps
  have hRef := refSq_bound hv zero_lt_one le_rfl hF hdF hc' hRanks91
  filter_upwards [hP,hU1 (1/1000) (by norm_num),hU0 (1/2) (by norm_num),H] with i hp hy hx hi
  have hdom : (R i).eval (hRaw91 F)≤(R i).eval
      (hRoughAll91 last first hWidth91 (hRho91/2) hRanks91 (rankSq F)) := by
    unfold Row.eval
    apply sum_le_sum
    intro z hz
    by_cases hw : (R i).w z=0
    · rw [hw,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (hraw_dominates91 _ (hx z hz hw) (hy z hz hw)) (hp z hz)
  exact (hdom.trans hi).trans (add_le_add_right (mul_le_mul_of_nonneg_left hRef (by positivity)) eps)
#print axioms h_projection_core91
end EHReflect.Arithmetic.Frozen91
