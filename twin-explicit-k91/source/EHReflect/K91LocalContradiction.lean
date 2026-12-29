import EHReflect.K91OppFocus
import EHReflect.K91ColumnFixedMerged
import EHReflect.K91LocalAssembly
import EHReflect.K91ShiftUniform
import EHReflect.K91Rank3Event
import EHReflect.K91BoundaryFixed
import EHReflect.K91RankLocalEvent
import EHReflect.K91FocusLocal
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology Moments
open DirectMark224

theorem local_rho_eq91 : localRho91=rho91 := by norm_num [localRho91,rho91,Resolution.K91.rho]
theorem local_broadG_eq91 : broadG91=exp91 65 := rfl

theorem local_odd_eq91 : focusOdd91=oppSwitchAbs91 := by
  funext w
  have hp : (decide ((last w).length%2=1)=true) ↔ Odd (last w).length := by
    rw [decide_eq_true_eq,Nat.odd_iff]
  unfold focusOdd91 oppSwitchAbs91
  rw [local_rho_eq91,local_broadG_eq91]
  by_cases h : (first w).length=1 ∧ rho91≤least (last w) ∧ Odd (last w).length
  · have h' : (first w).length=1 ∧ rho91≤least (last w) ∧ decide ((last w).length%2=1)=true := ⟨h.1,h.2.1,hp.mpr h.2.2⟩
    simp only [if_pos h,if_pos h']
  · have h' : ¬ ((first w).length=1 ∧ rho91≤least (last w) ∧ decide ((last w).length%2=1)=true) := fun q=>h ⟨q.1,q.2.1,hp.mp q.2.2⟩
    simp only [if_neg h,if_neg h']
theorem local_even_eq91 : focusEven91=localFocusEven91 := by
  funext w
  unfold focusEven91 localFocusEven91
  rw [local_rho_eq91,local_broadG_eq91] <;> rfl
theorem local_H_eq91 : focusH91=localFocusH91 := by
  funext w
  unfold focusH91 localFocusH91
  rw [local_rho_eq91]

theorem local_contradiction91 {u : Ultrafilter ℕ} {S : ℕ→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u:Filter ℕ),GoodBase (S i))
    {a0 a1 : Parts→ℝ} {B : ℝ}
    (ha0 : Ready u S (.reverse false d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a0)
    (ha1 : Ready u S (.reverse true d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a1)
    (hB : 0≤B)
    (hdef0 : 2*M u S coarse b-a0 [1]≤B)
    (hdef1 : 2*M u S coarse b-a1 [1]≤B)
    (hI : 0≤rearDelta91) (hbad : B+54325*(3*rearDelta91)<41/1000)
    (hOpp : ∀ᶠ i in (u:Filter ℕ),((board (S i)).switched d).eval oppSwitchAbs91<1/16) :
    False := by
  obtain ⟨C,hC,h3⟩ := rank3_abs_bound91 he hS hX
  let e : ℝ := min (1/100) (1/(256*(C+1)))
  have he0 : 0<e := by dsimp [e];positivity
  have he1 : e≤1/100 := min_le_left _ _
  have heC : 8*e*C≤1/32 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<256*(C+1))).mp (min_le_right (1/100:ℝ) (1/(256*(C+1))))
    nlinarith only [h,he0.le]
  have hd : 0<d := by norm_num [d,Resolution.K91.d]
  have hd' : d≤1/12 := by norm_num [d,Resolution.K91.d]
  have hBasic := Board.switch_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) false hd hd'
  have hSigned := (signed_main91 he hS hX).eventually (lt_mem_nhds (show (64935:ℝ)/1000<65 by norm_num))
  have hShift := shiftedSymE_error91 he hS hX (eps:=1/32) (by norm_num)
  have h2 := rankPoly_two_event91 he hS hX ha0 hB hdef0 hI (eps:=1/128) (by norm_num)
  have h4 := rankPoly_four_event91 he hS hX ha0 hB hdef0 hI (eps:=1/128) (by norm_num)
  have hEven := focusEven_event91 he hS hX ha1 hB hdef1 hI (eps:=1/128) (by norm_num)
  have hH := focusH_event91 he hS hX
  have hEB := compact_EB_event91 he hS hX
  have hK0 := compact_K0_event91 he hS hX
  have hSm := compact_smallB_event91 he hS hX
  have h2X := boundaryX_fixed91 he hS hX 2 (Or.inl rfl)
  have h4X := boundaryX_fixed91 he hS hX 4 (Or.inr rfl)
  have h2Y := boundaryY_fixed91 he hS hX 2 (Or.inl rfl)
  have h4Y := boundaryY_fixed91 he hS hX 4 (Or.inr rfl)
  have hh : ∀ᶠ i in (u:Filter ℕ),False := by
    filter_upwards [hBasic.unit e he0,hSigned,hEB,hShift,h3,hK0,hSm,hH,hOpp,hEven,h2,h4,h2X,h2Y,h4X,h4Y]
      with i hu hm hcorr hs h3' hk hsm hh ho hE h2' h4' hx2 hy2 hx4 hy4
    let R := (board (S i)).switched d
    have h3'' : R.eval (polyFull91 3 (8*e))≤1/32 := by
      have hEq : polyFull91 3 (8*e)=(8*e)•(fun w=>anyRankAbs91 3 broadMixed91 (first w) (last w)) := by
        funext w
        unfold polyFull91 anyRankAbs91
        split <;> simp [*] <;> ring
      rw [hEq,Row.smul]
      exact (mul_le_mul_of_nonneg_left h3' (by positivity)).trans heC
    have ho' : R.eval focusOdd91≤1/16 := by
      rw [local_odd_eq91]
      exact ho.le
    have H := localRow_assembly91 (R:=R) (Board.switch_pos _ hd hd') hB (show 0≤3*rearDelta91 by positivity) he0 he1 hu hm.le hcorr hs h3'' hk hsm
      (by rw [local_H_eq91]; exact hh)
      ho'
      (by rw [local_even_eq91]; exact hE)
      (by simpa [polyMain91,rankPolyMain91] using h2') (by simpa [polyMain91,rankPolyMain91] using h4')
      (by simpa [boundGamma91] using hx2) (by simpa [boundGamma91] using hy2)
      (by simpa [boundGamma91] using hx4) (by simpa [boundGamma91] using hy4)
    exact (not_le_of_gt hbad) H
  exact (NeBot.ne (inferInstance : NeBot (u : Filter ℕ))) (eventually_false_iff_eq_bot.mp hh)
#print axioms local_contradiction91
end EHReflect.Arithmetic.Frozen91
