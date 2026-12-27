import EHReflect.ResolutionTests

/-! The same tail constants must work at every resolution. This lets
us choose a fixed small-factor cutoff before the outer limit. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology Limit Path Arithmetic

variable {β : Type*} {u v : Ultrafilter ℕ} {r : Rates}
    {δ : ℕ → ℝ} {T : ℕ → Tables β}

def fronts (T : ℕ → Tables β) (s : Bool) :=
  diagonal (fun i => (T i).forward s)

def switches (T : ℕ → Tables β) (z : ℕ × (ℕ × ℕ)) :=
  (T z.2.1).switched z.1 z.2.2

def means (v : Ultrafilter ℕ) (T : ℕ → Tables β) (m : ℕ) :=
  limUnder (v : Filter ℕ) fun i => (T i).mean m

theorem eventually_le {x : ℝ} (hx : 0 < x) (hf : Tendsto δ v (𝓝 0)) :
    ∀ᶠ i in (v : Filter ℕ), δ i ≤ x :=
  hf.eventually (ge_mem_nhds hx)

theorem usable (j k : ℕ) : ∀ᶠ m in atTop, Step m ∧ 2*band m ≤ edge j k := by
  have ht : Tendsto (fun m => 2*band m) atTop (𝓝 0) := by
    simpa only [mul_zero] using band_zero.const_mul 2
  exact step_eventually.and (ht.eventually (ge_mem_nhds (edge_pos j k)))

variable (hf : Tendsto δ v (𝓝 0))
    (h : ∀ᶠ i in (v : Filter ℕ), Evidence u r (δ i) (T i))
include hf h

theorem merge_third (s : Bool) {m : ℕ} (hm : Step m) :
    ThirdTail (nested v u) (fronts T s) (width m) := by
  intro ε he
  have ht : Tendsto (fun j => 6*(rad j/width m)^2*r.thirdCost m) atTop (𝓝 0) := by
    simpa only [zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] using
      ((((rad_zero.div_const (width m)).pow 2).const_mul 6).mul_const (r.thirdCost m))
  have hs : ∀ᶠ j in atTop, 2 ≤ j ∧ rad j < 1/64 ∧
      6*(rad j/width m)^2*r.thirdCost m < ε :=
    (eventually_ge_atTop 2).and ((rad_zero.eventually (gt_mem_nhds (by norm_num))).and
      (ht.eventually (gt_mem_nhds he)))
  obtain ⟨j,hj,h₁,h₂⟩ := hs.exists
  refine ⟨rad j,rad_pos hj,by linarith only [h₁],nested_eventually.mpr ?_⟩
  filter_upwards [h,eventually_le (by norm_num : (0:ℝ) < 1/64) hf] with i hi hd
  exact (hi.smallThird hd s m hm _ (rad_pos hj) h₁.le).mono fun _ hh => hh.trans h₂.le

theorem merge_mixed_tail : mixedTail (nested v u) (switches T) := by
  intro j k ε he
  have ht : Tendsto (fun J => 8*Four.dy J*r.pairCost j k) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (Four.dy_zero.const_mul 8).mul_const (r.pairCost j k)
  obtain ⟨J,hJ⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨gap j k J,(gap_range j k J).1,(gap_range j k J).2,?_⟩
  filter_upwards [usable j k] with m hm
  apply nested_eventually.mpr
  filter_upwards [h,eventually_le (edge_pos j k) hf] with i hi hd
  exact (hi.smallPair j k hd m hm.1 hm.2 J).mono fun _ hh => hh.trans hJ.le

theorem merge_mixed_main : mixedMain (nested v u) (switches T) := by
  intro j k
  filter_upwards [usable j k] with m hm
  apply nested_tendsto (g:=fun _ => 1) _ tendsto_const_nhds
  filter_upwards [h,eventually_le (edge_pos j k) hf] with i hi hd
  exact hi.main j k hd m hm.1 hm.2

theorem merge_direction (s : Bool) :
    Direction (nested v u) (fronts T s) (switches T) (choice s) (choice (!s))
      (means v T) r.A := by
  constructor
  · refine ⟨diagonal_basic (h.mono fun _ hi => hi.front s),
      diagonal_unit (h.mono fun _ hi => hi.other s),
      nested_eventually.mpr (h.mono fun _ hi => hi.absent s),?_⟩
    filter_upwards [step_eventually] with m hm
    refine ⟨?_,merge_third hf h s hm⟩
    apply diagonal_fixed (M:=fun i => (T i).mean m)
    filter_upwards [h,eventually_le (width_pos hm.1) hf] with i hi hd
    exact hi.forward_fixed s m hm hd
  · filter_upwards [step_eventually] with m hm
    exact diagonal_basic (R:=fun i => (T i).switched m) (h.mono fun _ hi => hi.rear s m hm)
  · filter_upwards [step_eventually] with m hm
    apply diagonal_fixed (R:=fun i => (T i).switched m) (M:=fun i => (T i).mean m)
    filter_upwards [h,eventually_le (width_pos hm.1) hf] with i hi hd
    exact hi.reverse_fixed s m hm hd
  · filter_upwards [step_eventually] with m hm
    exact nested_eventually.mpr (h.mono fun _ hi => hi.link s m hm)
  · intro n b hb hl
    have hs : b < 1/12 := by
      unfold Four.rankFactor at hl
      nlinarith [show 0 ≤ b*n by positivity]
    have hz : Tendsto (fun m => b+2*band m) atTop (𝓝 b) := by
      simpa using (band_zero.const_mul 2).const_add b
    filter_upwards [step_eventually,hz.eventually (gt_mem_nhds hs)] with m hm hh
    have hi : ∀ᶠ i in (v : Filter ℕ),
        UpperRanks u ((T i).switched m) (choice s) (choice (!s)) b (2*band m) r.A :=
      (h.and (eventually_le hb hf)).mono fun i h₁ =>
        h₁.1.auxiliary s m hm b hb h₁.2 hh
    exact diagonal_upper (R:=fun i => (T i).switched m) hi n

theorem obstruction : False := by
  apply rows_impossible r.nn (merge_direction hf h false) (merge_direction hf h true)
    _ (merge_mixed_tail hf h) (merge_mixed_main hf h)
  filter_upwards [step_eventually] with m hm
  exact nested_eventually.mpr (h.mono fun _ hi => hi.noPair m hm)

#print axioms obstruction
end EHReflect.Resolution
