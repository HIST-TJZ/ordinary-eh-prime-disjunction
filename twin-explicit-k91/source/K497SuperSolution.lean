import K497LocalSide
import Mathlib.Analysis.SpecialFunctions.Integrals
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Filter Set Topology intervalIntegral

def barrier (C D h x : ℝ) : ℝ :=
  if x ≤ h then 2*C*x else 2*C*h + 2*D*(Real.log x-Real.log h)

theorem barrier_low {C D h x : ℝ} (hx : x ≤ h) :
    barrier C D h x = 2*C*x := if_pos hx

theorem barrier_high {C D h x : ℝ} (hx : h ≤ x) :
    barrier C D h x = 2*C*h + 2*D*(Real.log x-Real.log h) := by
  rcases eq_or_lt_of_le hx with rfl|hh
  · simp [barrier]
  · simp [barrier,not_le.mpr hh]

theorem barrier_nn {C D h x : ℝ} (hC : 0≤C) (hD : 0≤D) (hh : 0<h) (hx : 0≤x) :
    0≤barrier C D h x := by
  rcases le_total x h with ht|ht
  · rw [barrier_low ht]; positivity
  · rw [barrier_high ht]
    have hn : 0 ≤ Real.log x-Real.log h := sub_nonneg.mpr (Real.log_le_log hh ht)
    positivity

theorem barrier_cont {C D h : ℝ} (hh : 0<h) : Continuous (barrier C D h) := by
  unfold barrier
  refine continuous_if_le (f:=fun x : ℝ => x) (g:=fun _ : ℝ => h) continuous_id continuous_const ?_ ?_ ?_
  · exact (continuous_const.mul continuous_id).continuousOn
  · exact (continuousOn_const.add (continuousOn_const.mul
      ((Real.continuousOn_log.mono (by intro x hx; exact ne_of_gt (hh.trans_le hx))).sub continuousOn_const)))
  · intro x hx
    simp [hx]

theorem barrier_int {C D h x : ℝ} (hh : 0<h) (hx : h≤x) :
    (∫ u in (0:ℝ)..x, barrier C D h u) =
      C*h^2 + 2*C*h*(x-h) + 2*D*(x*Real.log x-x*Real.log h-x+h) := by
  have hc := barrier_cont (C:=C) (D:=D) hh
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=h)
    (hc.intervalIntegrable 0 h) (hc.intervalIntegrable h x)]
  have hlow : (∫ u in (0:ℝ)..h, barrier C D h u) = C*h^2 := by
    calc
      _ = ∫ u in (0:ℝ)..h, 2*C*u := intervalIntegral.integral_congr fun u hu => barrier_low
        ((by rwa [uIcc_of_le hh.le] at hu : u ∈ Icc 0 h).2)
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_id];ring
  have hhigh : (∫ u in h..x, barrier C D h u) =
      ∫ u in h..x, (2*C*h + 2*D*(Real.log u-Real.log h)) :=
    intervalIntegral.integral_congr fun u hu => barrier_high
        ((by rwa [uIcc_of_le hx] at hu : u∈Icc h x).1)
  rw [hlow,hhigh,intervalIntegral.integral_add
    (intervalIntegrable_const) (((intervalIntegrable_log' (a:=h) (b:=x)).sub intervalIntegrable_const).const_mul _),
    ]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_log' intervalIntegrable_const,integral_log,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem barrier_min_deficit {C D h x y : ℝ} (hh : 0<h) (hx : h≤x) (hy : x≤y)
    (hCD : 2*D≤C*h) :
    2*D*x + (∫ u in (0:ℝ)..y, barrier C D h (min u x)) ≤ y*barrier C D h x := by
  have hc : Continuous (fun u : ℝ => barrier C D h (min u x)) :=
    (barrier_cont (C:=C) (D:=D) hh).comp (continuous_id.min continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=x)
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x y)]
  have h₁ : (∫ u in (0:ℝ)..x, barrier C D h (min u x)) =
      ∫ u in (0:ℝ)..x, barrier C D h u := by
    apply intervalIntegral.integral_congr
    intro u hu
    change barrier C D h (min u x) = barrier C D h u
    rw [min_eq_left ((by rwa [uIcc_of_le (hh.le.trans hx)] at hu : u∈Icc 0 x).2)]
  have h₂ : (∫ u in x..y, barrier C D h (min u x)) =
      ∫ _ in x..y, barrier C D h x := by
    apply intervalIntegral.integral_congr
    intro u hu
    change barrier C D h (min u x) = barrier C D h x
    rw [min_eq_right ((by rwa [uIcc_of_le hy] at hu : u∈Icc x y).1)]
  rw [h₁,h₂,barrier_int hh hx,intervalIntegral.integral_const,smul_eq_mul,barrier_high hx]
  have h3 := mul_le_mul_of_nonneg_right hCD hh.le
  nlinarith only [h3]
#print axioms barrier_min_deficit
end EHReflect.Moments.K497
