import EHReflect.K91FrozenBand
import EHReflect.K91NumericR184SharpSimple
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments
open Resolution.K91Hybrid
open Resolution.ABudget
variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
theorem band_strict91 (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) (s : Bool) {a : Parts→ℝ}
    (ha : Ready u S (.direct s) coarse b 67 ((201/100)*b) (18*b) a)
    (hr : Realizes u (fun i=>coarseColumn91 ((board (S i)).front s) coarse b) 2 a)
    (hL : ∀ᶠ i in (u:Filter ι),((board (S i)).front s).eval
      ((orientedActive d t tau).indicator (marked first last f 2 (fun _=>1)))≤(Resolution.K91.LUpper:ℝ))
    (hJ : ∀ᶠ i in (u:Filter ι),((board (S i)).front s).eval
      ((orientedActive d t tau).indicator (marked first last f 2 List.prod))≤(Resolution.K91.JUpper:ℝ))
    (hR : ∀ᶠ i in (u:Filter ι),((board (S i)).front s).eval
      (fun w=>orientedGate d t tau w*(residualTest coarse b 20 w)^4)≤(Resolution.K91.RUpper57:ℝ)) :
    branchBand91 a d < (Resolution.K91.targetR184SharpSimple:ℝ) := by
  have hband := band_actual91 he hS hX s ha hr hL hJ hR
  rw [show (2:ℝ)^59=(Resolution.K91.W:ℝ) by norm_num [Resolution.K91.W]] at hband
  rw [show (6/(Resolution.K91.W:ℝ))*(Resolution.K91.RUpper57:ℝ)=
    6*(Resolution.K91.RUpper57:ℝ)/(Resolution.K91.W:ℝ) by ring] at hband
  have href : (Resolution.K91.RUpper57:ℝ)≤
      (17:ℝ)/2*(Resolution.K91.toll57:ℝ)*((5/10^13)/(b:ℝ)+32/10^11)+2/2^80 := by
    norm_num [Resolution.K91.RUpper57,Resolution.K91.toll57,b,Resolution.K91.b]
  exact hband.trans_lt (Resolution.K91.final_fixed_bill57R184SharpSimple
    (L:=(Resolution.K91.LUpper:ℝ)) (J:=(Resolution.K91.JUpper:ℝ)) (R:=(Resolution.K91.RUpper57:ℝ))
    (E2:=5334) (C0:=5/10^13) (C1:=32/10^11) le_rfl le_rfl le_rfl le_rfl le_rfl href)

theorem deficit_strict91 {a e : Parts→ℝ} {M : ℝ}
    (ha : Completion a M b 0 67) (hs : e [1]*switchWindow d=switchMoment a d)
    (hband : branchBand91 a d < (Resolution.K91.targetR184SharpSimple:ℝ)) :
    2*M-e [1]+(Resolution.K91.IR184SharpSimple:ℝ)<41/1000 := by
  have hb : 0<b := by norm_num [b,Resolution.K91.b]
  have hd : 0<d := by norm_num [d,Resolution.K91.d]
  have hd' : d≤1/256 := by norm_num [d,Resolution.K91.d]
  have hu := bridgePositive91 hb (by norm_num [b,Resolution.K91.b]) hd hd'
    (by norm_num) ha hs
  have hlog : Real.log (1/b)≤38 := by
    rw [show (1/b:ℝ)=2^38 by norm_num [b,Resolution.K91.b],Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hfee : (256/253:ℝ)*forwardBudget 67*b*(2+Real.log (1/b))≤(Resolution.K91.E:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (add_le_add_left hlog 2)
      (show 0≤(256/253:ℝ)*forwardBudget 67*b by unfold forwardBudget;positivity)
    convert h using 1 <;> norm_num [Resolution.K91.E,Resolution.K91.A,b,Resolution.K91.b,forwardBudget]
  have hw := (switchWindow_bounds hd (by linarith only [hd'])).1
  have hband' : 2*branchBand91 a d/switchWindow d <
      41/1000-(Resolution.K91.IR184SharpSimple:ℝ)-(Resolution.K91.E:ℝ) := by
    apply (div_lt_iff₀ hw).2
    have heq : 2*(Resolution.K91.targetR184SharpSimple:ℝ)=
      (41/1000-(Resolution.K91.IR184SharpSimple:ℝ)-(Resolution.K91.E:ℝ))*switchWindow d := by
      unfold Resolution.K91.targetR184SharpSimple switchWindow
      push_cast
      ring
    rw [←heq]
    exact mul_lt_mul_of_pos_left hband (by norm_num)
  linarith only [hu,hfee,hband']
#print axioms band_strict91
#print axioms deficit_strict91
end EHReflect.Arithmetic.Frozen91
