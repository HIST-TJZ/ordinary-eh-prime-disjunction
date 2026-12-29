import EHReflect.K91FrozenMoment
import EHReflect.K91SmallMoments
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter MeasureTheory Finset Limit Moments Moments.Coupled Moments.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rearDelta91 : ℝ := rearD091+rearD191*139

theorem rearD0_nn91 : 0≤rearD091 := by norm_num [rearD091,rearC91,rearS91,b,d,Resolution.K91.b,Resolution.K91.d]
theorem rearD1_nn91 : 0≤rearD191 := by norm_num [rearD191,rearS91,b,d,Resolution.K91.b,Resolution.K91.d]
theorem fineD0_nn91 : 0≤fineD091 := by norm_num [fineD091,f,Resolution.K91.f]
theorem fineD1_nn91 : 0≤fineD191 := by norm_num [fineD191,f,Resolution.K91.f]

theorem rearDelta_cast91 : rearDelta91 =
    (Resolution.K91.A*Resolution.K91.s^2/Resolution.K91.b*
      Resolution.K91.cap 39 139 Resolution.K91.s
      ((201/100*Resolution.K91.b+2*Resolution.K91.d)/Resolution.K91.s) 16 (27/10):ℚ) := by
  norm_num [rearDelta91,rearD091,rearD191,rearC91,rearS91,b,d,Resolution.K91.A,
    Resolution.K91.s,Resolution.K91.cap,Resolution.K91.b,Resolution.K91.d]

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} {a : Parts→ℝ}

theorem rear_paid91 {s : Bool}
    (ha : Ready u S (.reverse s d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a)
    {B v : ℝ} (hB : 0≤B) (hv : 0<v) (hb : 2*M u S coarse b-a [1]≤B) (R : ℕ) :
    (∑ n∈range R,if decide ((n+1)%2=1)=false then
      natInt n v 1 (fun l=> rankSq (exp91 65) l*a l) else 0) ≤
      (65/4)*(B+3*90090*rearDelta91) := by
  have H := paidExpWeighted91 hv ha.2.1.basic (fun l=>(ha.1.bounds l).1) ha.2.1.symm
    rearD0_nn91 rearD1_nn91 hB R false (by simpa using hb) (by simp)
    (fun k _=>rear_bounded91 ha k)
  norm_num [M2cap91,M3cap91] at H ⊢
  have hn : (12400229:ℝ)≤90090*139 := by norm_num
  have hp := mul_le_mul_of_nonneg_left hn rearD1_nn91
  unfold rearDelta91
  linarith only [H,hp]

theorem fine_paid91 {s : Bool}
    (ha : Ready u S (.direct s) fine f (27/2) (3*f) (26*f) a)
    {v : ℝ} (hv : 0<v) (hb : a [1]=0) (R : ℕ) :
    (∑ n∈range R,if decide ((n+1)%2=1)=true then
      natInt n v 1 (fun l=> rankSq (exp91 65) l*a l) else 0) ≤
      (65/4)*(Resolution.K91.DoddR184Sharp:ℝ) := by
  have H := paidExpWeighted91 hv ha.2.1.basic (fun l=>(ha.1.bounds l).1) ha.2.1.symm
    fineD0_nn91 fineD1_nn91 (B:=0) (by norm_num) R true
    (by simp [hb]) (by simp) (fun k _=>fine_bounded91 ha k)
  have he : (Resolution.K91.DoddR184Sharp:ℝ)=3*(fineD091*90122+fineD191*12404366) := by
    norm_num [Resolution.K91.DoddR184Sharp,Resolution.K91.Af,Resolution.K91.cap,
      fineD091,fineD191,f,Resolution.K91.f]
  simpa [M2cap91,M3cap91,he] using H

theorem rear_small91 {s : Bool}
    (ha : Ready u S (.reverse s d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a) :
    integralMom a [1,1] ≤ 2*M u S coarse b-a [1]+3*25*rearDelta91 ∧
    integralMom a [1,1,1,1] ≤ 2*M u S coarse b-a [1]+3*649*rearDelta91 := by
  have H2 := smallTwoEven91 ha.2.1.basic ha.2.1.symm
    (show 0≤rearD091+rearD191*4 from add_nonneg rearD0_nn91 (mul_nonneg rearD1_nn91 (by norm_num)))
    (rear_bounded91 ha 4)
  have H4 := smallFourEven91 ha.2.1.basic ha.2.1.symm
    (show 0≤rearD091+rearD191*8 from add_nonneg rearD0_nn91 (mul_nonneg rearD1_nn91 (by norm_num)))
    (rear_bounded91 ha 8)
  unfold rearDelta91
  constructor <;> linarith only [H2,H4,rearD1_nn91]
#print axioms rear_paid91
#print axioms fine_paid91
#print axioms rear_small91
end EHReflect.Arithmetic.Frozen91
