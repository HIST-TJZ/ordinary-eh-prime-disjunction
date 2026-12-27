import EHReflect.YoungTiny

/-! Apply the actual ordinary level to the same two-prefix majorant with the lighter product. -/
noncomputable section
namespace EHReflect.Resolution.Quadratic
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Opposite 

variable {u : Ultrafilter ℕ} {S : ℕ → ℕ} (c : Costs)

theorem wide_charge (he : EHAt (stride (1/64))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i)) (s : Bool) {m : ℕ} (hm : Step m)
    {ρ : ℝ} (hp : 0 < ρ) (h₁ : ρ ≤ 1/64) :
    ∀ᶠ i in (u : Filter ℕ), ((board (S i)).front s).eval
      ((tiny ρ).indicator (Opposite.wide (width m))) ≤ 6*(ρ/width m)^2*c.rates.thirdCost m := by
  have ho : (Mode.direct s).Allowed := trivial
  have hb := width_pos hm.1
  have hu : ρ < 1 := by linarith
  have hr := (Test.totalRapid_at_level he 2).to_zero.const_mul (c.base^2)
  rw [mul_zero] at hr
  filter_upwards [hX,hS.eventually (ho.stage (by norm_num : (0:ℝ)<1/64)),
    hS.eventually (sized_eventual hb (width_one hm.1)),
    hS.eventually (sized_eventual (by norm_num : (0:ℝ)<1/64) (by norm_num)),
    hS.eventually (hr.eventually (gt_mem_nhds zero_lt_one)),
    hS.eventually (log_gap_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))]
    with i hi hs hz hv hw hx
  have hm' : thirdMajor (S i) s (width m) ρ ≤ c.rates.thirdCost m :=
    (third_major c.hcap (c.hbase _ hb) hm.small hp h₁ (hs hi) hz hv).trans (add_le_add_left hw.le _)
  exact (wide_dominated s hb hp hu hx).trans (mul_le_mul_of_nonneg_left hm' (by positivity))


#print axioms wide_charge

end EHReflect.Resolution.Quadratic
