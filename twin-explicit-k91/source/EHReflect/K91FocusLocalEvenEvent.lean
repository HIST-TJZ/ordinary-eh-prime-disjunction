import EHReflect.K91FocusLocalPoint
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set
theorem focusEven_event91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i))
    {a : Parts→ℝ}
    (ha : Ready u S (.reverse true d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a)
    {B : ℝ} (hB : 0≤B) (hdef : 2*M u S coarse b-a [1]≤B)
    (hI : 0≤rearDelta91) {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),1/2*((board (S i)).switched d).eval localFocusEven91≤
      Real.sqrt (10492*(B+90090*(3*rearDelta91)))+eps := by
  let P : ℝ := 25826/10
  let A : ℝ := (65/4)*(B+3*90090*rearDelta91)
  let C : ℝ := 10492*(B+90090*(3*rearDelta91))
  have hp0 : 0≤P := by norm_num [P]
  have ha0 : 0≤A := by dsimp [A];positivity
  have hc : P*A/4≤C := by dsimp [P,A,C];nlinarith only [hB,hI]
  let k := fun eta : ℝ=>Real.sqrt (P*(A+eta)/4)
  have hk : Continuous k := by dsimp [k];fun_prop
  have h0 : k 0≤Real.sqrt C := by simpa [k] using Real.sqrt_le_sqrt hc
  have H := hk.continuousAt.eventually (gt_mem_nhds (h0.trans_lt (lt_add_of_pos_right _ heps)))
  obtain ⟨q,hq,hball⟩ := Metric.mem_nhds_iff.mp H
  let eta := q/2
  have hη : 0<eta := half_pos hq
  have hkt : k eta<Real.sqrt C+eps := hball (show eta∈Metric.ball (0:ℝ) q by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hη];dsimp [eta];linarith)
  have hd : 0<d := by norm_num [d,Resolution.K91.d]
  have hd' : d≤1/12 := by norm_num [d,Resolution.K91.d]
  have hL : Basic u (fun i=>(board (S i)).switched d) last first :=
    Board.switch_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) true hd hd'
  have hF : Basic u (fun i=>(board (S i)).switched d) first last :=
    Board.switch_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) false hd hd'
  have hE := reverse_expPaidActual91 hS true ha (v:=rho91/2)
    (by norm_num [rho91,Resolution.K91.rho]) (by norm_num [rho91,Resolution.K91.rho]) 1085
    (by decide) hB hdef hη
  filter_upwards [hL.pos,hL.unit (1/1000) (by norm_num),hF.unit (1/2) (by norm_num),
    localPF_event91 he hS hX,hE] with i hp hy hx hM hE'
  let R := (board (S i)).switched d
  have hdom : R.eval (fun w=>localFocusEven91 w^2)≤R.eval
      (parityRank91 last first b (rho91/2) 1085 false (rankSq (exp91 65))) := by
    unfold Row.eval
    apply sum_le_sum
    intro z hz
    by_cases hw : R.w z=0
    · rw [hw,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (focusEven_sq91 _ (hx z hz hw) (hy z hz hw)) (hp z hz)
  have hraw : R.eval (fun w=>localFocusEven91 w^2)≤A+eta := hdom.trans hE'
  have H := focus_cs91 R hp localFocusEven91 focusEven_gate91 hp0 (by positivity) hM hraw
  have H' : (1/2*R.eval localFocusEven91)^2≤P*(A+eta)/4 := by
    calc
      _ = (R.eval localFocusEven91)^2/4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right H (by norm_num)

  exact (Real.le_sqrt_of_sq_le H').trans hkt.le
#print axioms focusEven_event91
end EHReflect.Arithmetic.Frozen91
