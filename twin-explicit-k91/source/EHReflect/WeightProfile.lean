import EHReflect.WeightTransfer

/-! The two columns have a common Lipschitz bound on their full half-lines. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Four Mirror

structure Regular (F : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  bound : ∀ x, 0 ≤ x → |F x| ≤ 1
  slope : ∀ x, |deriv F x| ≤ 8

theorem profileSlope (n : ℕ) (x : ℝ) : |deriv (approximant n) x| ≤ 4 := by
  obtain ⟨hd,_⟩ := contDiff_infty_iff_deriv.mp turn_smooth
  have he : HasDerivAt (approximant n) (-deriv turn (location (Four.width n) x)) x := by
    have ht := ((hd (location (Four.width n) x)).hasDerivAt.comp x
      (loc_deriv (Four.width n) x)).const_mul (Four.width n)
    convert ht using 1
    have := Four.width_pos n
    field_simp
    ring
  rw [he.deriv,abs_neg]
  exact (Sharp.turn_bounds _).1

theorem rightRegular (n : ℕ) : Regular (approximant n) :=
  ⟨profile_smooth _,fun _ hx => approximant_le n hx,fun x =>
    (profileSlope n x).trans (by norm_num)⟩

theorem leftRegular (n : ℕ) : Regular (sym n) := by
  refine ⟨symSmooth n,fun _ hx => symBound n hx,?_⟩
  intro x
  have hd := (contDiff_infty_iff_deriv.mp (rightRegular n).smooth).1
  have he := ((hd x).hasDerivAt.add (((hasDerivAt_id' x).const_sub (1/2:ℝ)).add
    ((hd (1-x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_sub (1:ℝ))))).const_mul (1/2:ℝ)
  change |deriv (fun x => 1/2 * (approximant n x + (1/2-x+approximant n (1-x)))) x| ≤ 8
  erw [he.deriv]
  have hu := abs_le.mp (profileSlope n x)
  have hv := abs_le.mp (profileSlope n (1-x))
  apply abs_le.mpr
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

variable {F : ℝ → ℝ}

theorem Regular.cost (h : Regular F) : SmoothCost 1 8 F := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp h.smooth
  exact ⟨fun x hx => (h.bound x hx).trans (by norm_num),deriv F,
    fun x => (hd x).hasDerivAt,hc.continuous,fun x _ => h.slope x⟩

#print axioms profileSlope
#print axioms rightRegular
#print axioms leftRegular
#print axioms Regular.cost
end EHReflect.Resolution.Weighted
