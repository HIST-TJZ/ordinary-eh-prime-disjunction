import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Triangle versions of Fubini. The integrands need only be integrable on the square. -/
noncomputable section
namespace EHReflect
open MeasureTheory Filter Set

def boxMeasure (s : ℝ) : Measure ℝ := volume.restrict (Icc 0 s)
def BoxIntegrable (s : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  Integrable (Function.uncurry f) ((boxMeasure s).prod (boxMeasure s))

theorem box_continuous {s : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) : BoxIntegrable s f := by
  unfold BoxIntegrable boxMeasure
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem int_Icc {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ x in Icc a b, g x) = ∫ x in a..b, g x := by
  rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]

theorem box_int {s : ℝ} (hs : 0 ≤ s) (g : ℝ → ℝ) :
    (∫ x, g x ∂boxMeasure s) = ∫ x in (0:ℝ)..s, g x := int_Icc hs g

theorem rect_restrict_swap {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ → ℝ}
    (hf : BoxIntegrable s f)
    (P : Set (ℝ × ℝ)) (hp : MeasurableSet P)
    (l r : ℝ → ℝ)
    (hl : ∀ x ∈ Icc 0 s, (∫ y, P.indicator (Function.uncurry f) (x,y) ∂boxMeasure s) = l x)
    (hr : ∀ y ∈ Icc 0 s, (∫ x, P.indicator (Function.uncurry f) (x,y) ∂boxMeasure s) = r y) :
    IntervalIntegrable l volume 0 s ∧ IntervalIntegrable r volume 0 s ∧
    (∫ x in (0:ℝ)..s, l x) = ∫ y in (0:ℝ)..s, r y := by
  let m := boxMeasure s
  letI : IsFiniteMeasure m := by unfold m boxMeasure; infer_instance
  let g := P.indicator (Function.uncurry f)
  have hi : Integrable g (m.prod m) := (show Integrable _ _ from hf).indicator hp
  have hleft : (fun x => ∫ y, g (x,y) ∂m) =ᶠ[ae m] l := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with x hx
    exact hl x hx
  have hright : (fun y => ∫ x, g (x,y) ∂m) =ᶠ[ae m] r := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with y hy
    exact hr y hy
  refine ⟨?_,?_,?_⟩
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr
      (hi.integral_prod_left.congr hleft)
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr
      (hi.integral_prod_right.congr hright)
  · rw [← box_int hs l, ← box_int hs r, ← integral_congr_ae hleft, ← integral_congr_ae hright]
    exact integral_integral_swap (f:=fun x y => g (x,y)) hi

theorem tri_down {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ → ℝ}
    (hf : BoxIntegrable s f) :
    IntervalIntegrable (fun x => ∫ y in (0:ℝ)..s-x, f x y) volume 0 s ∧
    IntervalIntegrable (fun y => ∫ x in (0:ℝ)..s-y, f x y) volume 0 s ∧
    (∫ x in (0:ℝ)..s, ∫ y in (0:ℝ)..s-x, f x y) =
    ∫ y in (0:ℝ)..s, ∫ x in (0:ℝ)..s-y, f x y := by
  apply rect_restrict_swap hs hf {p | p.1 + p.2 ≤ s}
    (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  · intro x hx
    have h : {y : ℝ | x+y ≤ s} ∩ Icc 0 s = Icc 0 (s-x) := by
      ext y
      simp only [mem_inter_iff,mem_setOf_eq,mem_Icc]
      constructor
      · rintro ⟨h,hy,_⟩; exact ⟨hy,by linarith⟩
      · rintro ⟨h,hy⟩; exact ⟨by linarith, h,by linarith [hx.1]⟩
    have hm : MeasurableSet {y : ℝ | x+y ≤ s} :=
      measurableSet_le (measurable_const.add measurable_id) measurable_const
    change (∫ y, {y : ℝ | x+y ≤ s}.indicator (f x) y ∂boxMeasure s) = _
    rw [integral_indicator hm,boxMeasure,Measure.restrict_restrict hm,h,int_Icc (by linarith [hx.2])]
  · intro y hy
    have h : {x : ℝ | x+y ≤ s} ∩ Icc 0 s = Icc 0 (s-y) := by
      ext x
      simp only [mem_inter_iff,mem_setOf_eq,mem_Icc]
      constructor
      · rintro ⟨h,hx,_⟩; exact ⟨hx,by linarith⟩
      · rintro ⟨h,hx⟩; exact ⟨by linarith,h,by linarith [hy.1]⟩
    have hm : MeasurableSet {x : ℝ | x+y ≤ s} :=
      measurableSet_le (measurable_id.add measurable_const) measurable_const
    change (∫ x, {x : ℝ | x+y ≤ s}.indicator (fun x => f x y) x ∂boxMeasure s) = _
    rw [integral_indicator hm,boxMeasure,Measure.restrict_restrict hm,h,int_Icc (by linarith [hy.2])]

theorem tri_order {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ → ℝ}
    (hf : BoxIntegrable s f) :
    IntervalIntegrable (fun x => ∫ y in x..s, f x y) volume 0 s ∧
    IntervalIntegrable (fun y => ∫ x in (0:ℝ)..y, f x y) volume 0 s ∧
    (∫ x in (0:ℝ)..s, ∫ y in x..s, f x y) =
    ∫ y in (0:ℝ)..s, ∫ x in (0:ℝ)..y, f x y := by
  apply rect_restrict_swap hs hf {p | p.1 ≤ p.2} (measurableSet_le measurable_fst measurable_snd)
  · intro x hx
    have h : Ici x ∩ Icc 0 s = Icc x s := by
      ext y
      simp only [mem_inter_iff,mem_Ici,mem_Icc]
      exact ⟨fun a => ⟨a.1,a.2.2⟩, fun a => ⟨a.1,hx.1.trans a.1,a.2⟩⟩
    change (∫ y, (Ici x).indicator (f x) y ∂boxMeasure s) = _
    rw [integral_indicator measurableSet_Ici, boxMeasure,
      Measure.restrict_restrict measurableSet_Ici,h,int_Icc hx.2]
  · intro y hy
    have h : Iic y ∩ Icc 0 s = Icc 0 y := by
      ext x
      simp only [mem_inter_iff,mem_Iic,mem_Icc]
      exact ⟨fun a => ⟨a.2.1,a.1⟩, fun a => ⟨a.2,a.1,a.2.trans hy.2⟩⟩
    change (∫ x, (Iic y).indicator (fun x => f x y) x ∂boxMeasure s) = _
    rw [integral_indicator measurableSet_Iic, boxMeasure,
      Measure.restrict_restrict measurableSet_Iic,h,int_Icc hy.1]

#print axioms tri_down
#print axioms tri_order
end EHReflect
