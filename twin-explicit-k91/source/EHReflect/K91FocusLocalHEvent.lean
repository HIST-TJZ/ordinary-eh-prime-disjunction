import EHReflect.K91FocusLocalPoint
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set
theorem focusH_event91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) :
    ∀ᶠ i in (u:Filter ι),1/2*((board (S i)).switched d).eval localFocusH91≤332/1000 := by
  -- raw-square bound is independent of the filter index
  have hd : 0<d := by norm_num [d,Resolution.K91.d]
  have hd' : d≤1/12 := by norm_num [d,Resolution.K91.d]
  filter_upwards [localPF_event91 he hS hX,broadH_raw_actual91 he hS hX] with i hp hh
  have H := focus_cs91 ((board (S i)).switched d) (Board.switch_pos _ hd hd') localFocusH91 focusH_gate91
    (by norm_num : 0≤(25826:ℝ)/10) (by norm_num : 0≤(17:ℝ)/100000) hp
    (by simpa [focusH_sq91,hD91,d,Resolution.K91.d] using hh)
  have hs : (1/2*((board (S i)).switched d).eval localFocusH91)^2≤(332/1000:ℝ)^2 := by nlinarith only [H]
  exact le_trans (Real.le_sqrt_of_sq_le hs) (by rw [Real.sqrt_sq (by norm_num : (0:ℝ)≤332/1000)])

#print axioms focusH_event91
end EHReflect.Arithmetic.Frozen91
