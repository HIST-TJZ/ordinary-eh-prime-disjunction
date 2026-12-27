import EHReflect.JoinBound91
noncomputable section
namespace EHReflect.Arithmetic.Quartic91
open Set MeasureTheory Filter Topology
open scoped ContDiff

theorem R1_smooth : ContDiff ℝ ∞ R1 := by unfold R1;exact ((contDiff_id.pow 2).neg.add ((contDiff_const.mul contDiff_id).div_const _)).sub contDiff_const
theorem R2_smooth : ContDiff ℝ ∞ R2 := by unfold R2;exact ((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const
theorem R3_smooth : ContDiff ℝ ∞ R3 := by unfold R3;exact contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _)

theorem smooth_eq_corr {e : ℝ} (he : 0<e) : smooth e = fun x=>P0 x+corr R1 1 e 0 x+corr R2 c e 0 x+corr R3 L e 1 x := by
  funext x
  unfold smooth corr step
  simp only [add_zero]
  rw [show (x-(L-e))/e=(x-L)/e+1 by field_simp [he.ne'];ring]

theorem smooth_d {e : ℝ} (he : 0<e) (x : ℝ) :
    deriv (smooth e) x=p0d x+corrD R1 1 e 0 x+corrD R2 c e 0 x+corrD R3 L e 1 x := by
  rw [smooth_eq_corr he]
  exact ((((P0d x).add (corr_deriv R1_smooth 1 e 0 x)).add (corr_deriv R2_smooth c e 0 x)).add
    (corr_deriv R3_smooth L e 1 x)).deriv

theorem smooth_dd {e : ℝ} (he : 0<e) (x : ℝ) :
    deriv (deriv (smooth e)) x=p0dd x+corrDD R1 1 e 0 x+corrDD R2 c e 0 x+corrDD R3 L e 1 x := by
  rw [show deriv (smooth e)=fun x=>p0d x+corrD R1 1 e 0 x+corrD R2 c e 0 x+corrD R3 L e 1 x from funext (smooth_d he)]
  exact ((((P0dd x).add (corr_deriv2 R1_smooth 1 e 0 x)).add (corr_deriv2 R2_smooth c e 0 x)).add
    (corr_deriv2 R3_smooth L e 1 x)).deriv

theorem smooth_bounded : ∃ B,0≤B ∧ ∀ e,0<e → e≤1 → ∀ x∈Icc (0:ℝ) L,
    |deriv (smooth e) x|≤B ∧ |deriv (deriv (smooth e)) x|≤B := by
  obtain ⟨B1,h1,h1'⟩ := corr_bounded R1_smooth (c:=1) (o:=0) le_rfl zero_le_one
  obtain ⟨B2,h2,h2'⟩ := corr_bounded R2_smooth (c:=c) (o:=0) le_rfl zero_le_one
  obtain ⟨B3,h3,h3'⟩ := corr_bounded R3_smooth (c:=L) (o:=1) zero_le_one le_rfl
  obtain ⟨A,hA,hA'⟩ := compact_bound (continuous_iff_continuousAt.mpr fun x=>(P0dd x).continuousAt) 0 L
  have hp : Continuous p0dd := continuous_const.mul (continuous_id.pow 2)
  obtain ⟨C,hC,hC'⟩ := compact_bound hp 0 L
  refine ⟨A+C+B1+B2+B3,by positivity,fun e he he' x hx=>?_⟩
  rw [smooth_d he,smooth_dd he]
  constructor
  · exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
       (add_le_add ((abs_add_le _ _).trans (add_le_add (hA' _ hx) (h1' e he he' x hx).1)) (h2' e he he' x hx).1))
       (h3' e he he' x hx).1)).trans (by linarith)
  · exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
       (add_le_add ((abs_add_le _ _).trans (add_le_add (hC' _ hx) (h1' e he he' x hx).2)) (h2' e he he' x hx).2))
       (h3' e he he' x hx).2)).trans (by linarith)

#print axioms smooth_bounded
end EHReflect.Arithmetic.Quartic91
