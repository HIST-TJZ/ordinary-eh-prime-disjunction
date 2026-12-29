import EHReflect.K91RankPaidActual
import EHReflect.ABudgetFlipFrontAt
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Moments.Coupled Set
open Resolution
abbrev flipN91 : ℕ := 2^90-1
abbrev flipB91 : ℝ := Path.rad flipN91
abbrev flipA91 : ℝ := ABudgetRateHalf.amount
variable {u : Ultrafilter ℕ} {S : ℕ→ℕ}

theorem flip_ready91 (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hbad : ∀ i, Bad (S i)) :
    ∃ a, Family u (samples (fun i=>(board (S i)).front false) last first flipB91 flipB91)
      (flipA91/flipB91) a ∧ Completion a (common u S flipB91) flipB91 0 flipA91 ∧ a [1]=0 := by
  have hX : ∀ᶠ i in (u:Filter ℕ),GoodBase (S i) := Eventually.of_forall fun i=>(hbad i).1
  have hp : EHAt (level flipN91) := by
    have h : level flipN91=2^91 := by decide
    rwa [h]
  have he' : EHAt (stride flipB91) := supported (by decide : 64≤flipN91) hp le_rfl
  have hb : 0<flipB91 := by norm_num [flipB91,Path.rad]
  have hb' : flipB91≤1 := by norm_num [flipB91,Path.rad]
  let o := Mode.direct false
  have ho : o.Allowed := trivial
  have hEH : EHAt (stride (flipB91+o.loss)) := by simpa [o,Mode.loss] using he'
  have hroom : flipB91+o.loss<1/12 := by norm_num [flipB91,Path.rad,o,Mode.loss]
  have h₁ := ShortShift.exchanged_rank hEH ho Sharp.guardEventually hS hX hb hb' ABudgetRateHalf.allowed
  have h₂ := ABudgetFlip.powers hEH hS hX ho hb hroom
  have h₃ := ABudgetRateHalf.average hS hb hb'
  obtain ⟨a,ha,hc⟩ := fixed_density (show 0<flipB91+o.loss by simpa [o,Mode.loss] using hb)
    h₃ reverseFacing (Eventually.of_forall (fun i=>Board.front_pos (board (S i)) false))
    (Board.front_other (E:=fun i=>board (S i)) hS false)
    (Eventually.of_forall (fun i=>Board.ordered_other (board (S i)) false)) h₁ h₂
  have h0 := ha.noFirst (Eventually.of_forall fun i=>Alternate.absent _ (hbad i))
  change Family u (samples (fun i=>(board (S i)).front false) last first flipB91 (flipB91+0))
    (flipA91/flipB91) a at ha
  rw [add_zero] at ha
  exact ⟨a,ha,hc,h0⟩

def flipD091 : ℝ := flipA91*flipB91*4544
def flipD191 : ℝ := flipA91*flipB91*(4*400^3*flipB91)
def flipDodd91 : ℝ := 3*(flipD091*90122+flipD191*12404366)
theorem flip_weighted91 {a : Parts→ℝ}
    (ha : Completion a (common u S flipB91) flipB91 0 flipA91) (N : ℕ) :
    Moments.Coupled.Bounded (integralMom (error (signed (common u S flipB91) a))) N
      ((N:ℝ)*(flipD091+flipD191*N)) 0 := by
  have hb : 0<flipB91 := by norm_num [flipB91,Path.rad]
  have hlog : Real.log (1/(400*flipB91))≤91 := by
    have hh : 1/(400*flipB91)≤(2:ℝ)^91 := by norm_num [flipB91,Path.rad]
    have h := Real.log_le_log (by positivity : 0<1/(400*flipB91)) hh
    rw [Real.log_pow] at h
    calc
      _ ≤ (91:ℝ)*Real.log 2 := by exact_mod_cast h
      _ ≤ 91*1 := mul_le_mul_of_nonneg_left (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]) (by norm_num)
      _ = 91 := by ring
  have hm : Almost (fun l => 400*flipB91<firstVal l →
    |quad (common u S flipB91) a l|≤flipA91*4*flipB91/flipB91 ∧
    |cubic (common u S flipB91) a l|≤flipA91*4^2*flipB91^2/flipB91) := by
    intro n
    filter_upwards [ha.moments n] with l hl hlt
    have hh : 100*Moments.cutoff flipB91 0≤firstVal l := by
      unfold Moments.cutoff
      linarith
    have hr := hl hh
    simpa [Moments.cutoff,mul_assoc,mul_pow] using hr
  have h := Moments.K497.weighted_cap91 ha (s:=flipB91) (c:=4) (H:=400) (L:=91)
    (by norm_num [flipA91,ABudgetRateHalf.amount]) hb hb (by norm_num) (by norm_num)
    (by norm_num [flipB91,Path.rad]) (by norm_num) hlog hm N
  have hD0 : flipA91*flipB91^2/flipB91*max (2*4*400) (4*400+2*4^2*(1+91))=flipD091 := by
    norm_num [flipD091,flipA91,ABudgetRateHalf.amount,flipB91,Path.rad]
  have hD1 : flipA91*flipB91^2/flipB91*(4*400^3*flipB91)=flipD191 := by
    norm_num [flipD191,flipA91,ABudgetRateHalf.amount,flipB91,Path.rad]
  rw [hD0,hD1] at h
  exact h

theorem flip_paid91 {a : Parts→ℝ}
    (ha : Completion a (common u S flipB91) flipB91 0 flipA91)
    (hnn : ∀ l,0≤a l) (h0 : a [1]=0) {v : ℝ} (hv : 0<v) (N : ℕ) :
    (∑ n∈range N,if decide ((n+1)%2=1)=true then natInt n v 1 (fun l=>rankSq (exp91 65) l*a l) else 0)
      ≤(65/4)*flipDodd91 := by
  have h := paidExpWeighted91 hv ha.basic hnn ha.symm
    (show 0≤flipD091 by norm_num [flipD091,flipA91,ABudgetRateHalf.amount,flipB91,Path.rad])
    (show 0≤flipD191 by norm_num [flipD191,flipA91,ABudgetRateHalf.amount,flipB91,Path.rad])
    (B:=0) (by norm_num) N true (by simp [h0]) (by simp) (fun k _=>flip_weighted91 ha k)
  simpa [M2cap91,M3cap91,flipDodd91] using h

theorem flip_focus_strict91 :
    (32:ℝ)^2*4/(Resolution.K91.rho:ℝ)*(65/4)*flipDodd91<1/256 := by
  norm_num [flipDodd91,flipD091,flipD191,flipA91,ABudgetRateHalf.amount,flipB91,Path.rad,Resolution.K91.rho]

#print axioms flip_ready91
#print axioms flip_weighted91
#print axioms flip_paid91
#print axioms flip_focus_strict91
end EHReflect.Arithmetic.Frozen91
