import EHReflect.ABudgetOppSplitPoint
import EHReflect.OppLimit

/-! On the retained weak limit the reflected factor is exactly the singleton test. The other factor is unchanged. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetOppSplit
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo Mirror
open ABudgetFlip (Data)
open Alternate (reflected_limit bill focus focus_cont)

variable {v : Ultrafilter ℕ} {ρ P : ℝ} {j k : ℕ}
variable {m L a s G q : ℕ} {S : ℕ → ℕ} {c : Parts → ℝ} {d : ℝ}

theorem upper (b : Budget m L s G q) (hcapacity : L+1 ≤ a) (hlimit : a+6 ≤ 64*m)
    (hpay : 6+20+64*m+8+5*(L+a+4)+5 ≤ 2^s) (h : Data v S m c)
    (hs : Tendsto S v atTop) (hρ : Down 2 ρ (-L)) (hρ' : ρ < 1) (hd : 0 < d)
    (hd' : d ≤ 1/12) (hb : Path.width (2^m) ≤ d)
    (ha : OpenRows v (fun i => trim ρ ((board (S i)).switched d)) first last P)
    (hl : ∀ᶠ i in (v : Filter ℕ),
      5/16 ≤ (trim ρ ((board (S i)).switched d)).eval (blend j k)) : False := by
  let E := fun i => board (S i)
  have he : Tendsto (fun i => (E i).X) v atTop := hs
  have h₁ := Board.switch_basic he false hd hd'
  have h₂ := Board.switch_basic he true hd hd'
  obtain ⟨x,hx,hy⟩ := reflected_limit hρ.pos hρ'
    (Eventually.of_forall (fun i => trim_retains ρ ((E i).switched d)))
    (h₁.pos.mono fun _ hi => trim_pos _ hi)
    (trim_unit _ h₁.unit) (trim_unit _ h₂.unit) ha j k
  have hu : x ≤ bill L s c + highBill L a s c := by
    have ht := (b.limit_sum h hs).add (high_limit_sum b.main hlimit h hs (a:=a) (L:=L) (s:=s))
    apply le_of_tendsto_of_tendsto hy ht
    filter_upwards [(Board.near_zero he).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i hi
    have hp := compare b hcapacity hρ hd hd' hb hi.le k
    simpa only [Row.eval,mul_add,sum_add_distrib] using hp
  linarith only [ge_of_tendsto hx hl,hu,b.amount h,high_amount b.main h hpay]

#print axioms upper

end EHReflect.Resolution.ABudgetOppSplit
