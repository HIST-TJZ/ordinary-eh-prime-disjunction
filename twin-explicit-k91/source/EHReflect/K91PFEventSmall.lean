import EHReflect.K91PFPoint
import EHReflect.K91PFMass
import EHReflect.Frozen91
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology Finset
open DirectMark224
set_option maxHeartbeats 400000

theorem localPF_event91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) :
    ∀ᶠ i in (u:Filter ι),((board (S i)).switched d).eval
      (fun w=>localPF91 (first w) (last w))≤25826/10 := by
  let e : ℝ := 1/10^6
  let o := Mode.reverse false d
  let A : ℝ := 5563/13000
  let R : ℝ := 3/3250
  have ho : o.Allowed := by norm_num [o,Mode.Allowed,d,Resolution.K91.d]
  have he' := eh_at_frozen (δ:=e) he (by norm_num [e,f,Resolution.K91.f])
  have H := roughPair_two_event91 (o:=o) (A:=A) (R:=R) (eps:=1/10) he' ho
    (by norm_num [e]) hS hX (by norm_num [A]) (by norm_num [A])
    (by norm_num [R]) (by norm_num [R]) (by norm_num [A,R,e,o,Mode.loss,d,Resolution.K91.d]) (by norm_num)
  filter_upwards [H,hS.eventually (log_gap_zero.eventually (gt_mem_nhds (show (0:ℝ)<1/10 by norm_num)))] with i hi hg
  change (o.row (board (S i))).eval (fun w=>localPF91 (o.a w) (o.c w))≤_
  rw [Mode.count_sym (o:=o) ho _ _ (fun _ _ _ _ h h'=>by simp [localPF91,h.length_eq,least_perm h']),board_L]
  exact ((ho.count_mono (X:=S i) (fun Y Z hY hZ=>localPF_point91 hY hZ hg.le)).trans hi).trans (by norm_num [A,R])
#print axioms localPF_event91
end EHReflect.Arithmetic.Frozen91
