import EHReflect.K91OppFocus
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set

theorem opp_pay_strict91 :
    (32:ℝ)*(alpha91*(4/rho91)+(1/(4*alpha91))*((65/4)*flipDodd91+1/2^44))<1/16 := by
  norm_num [alpha91,rho91,flipDodd91,flipD091,flipD191,flipA91,Resolution.ABudgetRateHalf.amount,
    flipB91,Path.rad,Resolution.K91.rho]

theorem opp_actual_cap91 {u : Ultrafilter ℕ} {S : ℕ→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hbad : ∀ i, Bad (S i))
    (hMass : ∀ᶠ i in (u:Filter ℕ),((board (S i)).front false).eval oppMassGate91≤4/rho91) :
    ∀ᶠ i in (u:Filter ℕ),((board (S i)).switched d).eval oppSwitchAbs91<1/16 := by
  have hE := flip_expPaidActual91 he hS hbad (v:=rho91/2)
    (by norm_num [rho91,Resolution.K91.rho]) (by norm_num [rho91,Resolution.K91.rho])
    2167 le_rfl (eps:=1/2^44) (by positivity)
  have hlog : ∀ᶠ i in (u:Filter ℕ),Real.log 3/(board (S i)).L≤1/2 := by
    have ht := log_gap_zero.comp hS
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono fun i hi=>hi.le
  filter_upwards [hE,hMass,hlog] with i hi hm hl
  let D := board (S i)
  let R := D.front false
  let P := parityRank91 last first flipB91 (rho91/2) 2167 true (rankSq (exp91 65))
  have hrow : R.eval oppFrontAbs91≤alpha91*R.eval oppMassGate91+(1/(4*alpha91))*R.eval P := by
    have h := Row.mono (D.front_pos false)
      (f:=oppFrontAbs91) (g:=alpha91 • oppMassGate91+(1/(4*alpha91)) • P)
      (fun z hz=>front_gate_dominance91 D hl hz)
    rw [Row.add,Row.smul,Row.smul] at h
    exact h
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hm (by positivity : 0≤alpha91))
        (mul_le_mul_of_nonneg_left hi (by positivity : 0≤1/(4*alpha91)))
  have H := (opp_switch_compare91 D hl).trans
    (mul_le_mul_of_nonneg_left (hrow.trans hbound) (by norm_num))
  exact H.trans_lt opp_pay_strict91
#print axioms opp_actual_cap91
end EHReflect.Arithmetic.Frozen91
