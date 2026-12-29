import EHReflect.MirrorBasic

/-! A single ordinary EH estimate on the product of a wide and a narrow test. -/
noncomputable section
namespace EHReflect.Resolution.Mirror
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short

def blend (j k : ℕ) (w : Pair) := Q (sym j) (first w) * Q (approximant k) (last w)

theorem symSmooth (j : ℕ) : ContDiff ℝ ∞ (sym j) := by
  have h : ContDiff ℝ ∞ (approximant j) := profile_smooth _
  exact contDiff_const.mul (h.add ((contDiff_const.sub contDiff_id).add
    (h.comp (contDiff_const.sub contDiff_id))))

theorem blendCont (j k : ℕ) : Continuous (blend j k) :=
  ((Q_cont (symSmooth j).continuous).comp fst_cont).mul
    ((Q_cont (Four.profile_smooth (Four.width k)).continuous).comp snd_cont)

theorem symAtZero (j : ℕ) : HasDerivAt (sym j) (-1) 0 := by
  apply (approximant_at_zero j).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1/4)] with x hx
  have hu := Four.width_le j
  rw [sym,dual,approximant,profile_linear (Four.width_pos _) (by linarith only [hu,hx]),
    profile_zero (Four.width_pos _) (by linarith only [Four.width_pos j,hx])]
  ring

def symLane (j : ℕ) := Lane.linear (sym j)

theorem symNorm (j : ℕ) :
    Tendsto (fun X => Test.norm X (symLane j)) atTop (𝓝 1) := by
  obtain ⟨B,hB⟩ := smooth_cost (b:=1) (symSmooth j) (fun x hx => symEnds j x hx.le) 6
  simpa only [(symAtZero j).deriv,neg_neg] using single_tendsto (k:=0) (symEnds j) hB

variable {u : Ultrafilter ℕ} {S : ℕ → ℕ} {d : ℝ}

theorem signed (j k : ℕ) (hj : j = k+2) (he : EHAt (stride (edge j k)))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    (hd : 0 < d) (hd' : d ≤ 1/12) (hl : 2*d ≤ edge j k) :
    Tendsto (fun i => ((board (S i)).switched d).eval (blend j k)) u (𝓝 1) := by
  let J := Test.purePair (symLane j) (halfLane k)
  let o := Mode.reverse false d
  have ho : o.Allowed := ⟨hd,hd'⟩
  have hA : (symLane j).Controls 1 (wide j) :=
    Lane.linear_ctrl (fun _ hx => symBound j hx) (fun _ ht => symZero j ht.le)
  obtain ⟨B,hB⟩ := half_ctrl k
  have ht : ∀ᶠ i in (u : Filter ℕ), J.ShortTest o (S i) 0 {1} (edge j k) (1*B) := by
    filter_upwards [hS.eventually window_eventual] with i hi
    apply Test.pair_short hA hB _ hi.log_pos
    change _ ≤ 1-2*d-edge j k
    have hu : Four.width j = Four.width k/4 := by rw [hj,width_succ,width_succ];ring
    unfold wide
    linarith only [hl,edge_first j k,hu,Four.width_pos j]
  have hv : Tendsto (fun i => J.value (S i) 0 {1}) u (𝓝 1) := by
    simp only [J,Test.pair_value]
    simpa only [one_mul] using ((symNorm j).comp hS).mul ((half_norm k).comp hS)
  have hh := Test.observe_limit_at_level (J:=fun _ => J) (K:=fun _ => {1}) he ho (edge_pos j k)
    hS hX ht hv
  apply hh.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only [J]
  rw [Test.pair_observed]
  exact (Mode.count_sym (o:=o) ho (board (S i))
    (fun x z => Q (sym j) x * Q (approximant k) z)
    (fun _ _ _ _ h h' => congrArg₂ (· * ·) (Q_perm h _) (Q_perm h' _))).symm

#print axioms symSmooth
#print axioms symAtZero
#print axioms symNorm
#print axioms signed

end EHReflect.Resolution.Mirror
