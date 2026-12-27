import EHReflect.GeoAtom

/-! Amplifying the geometric degree makes the marked lower bound independent of the rank. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

open Geo
variable {M r : ℕ} {x : ℝ}

def portion (r : ℕ) := 1-1/(4*(r:ℝ))

theorem portionBounds (hr : 0 < r) : 0 ≤ portion r ∧ portion r ≤ 1 := by
  have hv : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 4*(r:ℝ))).mpr
    (by linarith only [hv])),sub_le_self _ (by positivity)⟩

theorem portionPower (hr : 0 < r) : (1/2:ℝ) ≤ portion r ^ (2*r) := by
  have hb := (portionBounds hr).1
  unfold portion at *
  rw [sub_eq_add_neg]
  apply le_trans _ (one_add_mul_le_pow (by linarith only [hb] : -2 ≤ -(1/(4*(r:ℝ)))) (2*r))
  push_cast
  have hv : 0 < (r:ℝ) := by exact_mod_cast hr
  apply le_of_eq
  field_simp
  ring

theorem geomStrong (hr : 0 < r) (hm : Odd M) (hx : 0 < x) (h : 4*(r:ℝ) ≤ (M:ℝ)*x) :
    portion r ≤ x * geom M x := by
  rw [geomMul]
  rcases le_total x 1 with he|he
  · have ha : 4*(r:ℝ) ≤ (1+x)^M := by
      apply le_trans _ (one_add_mul_le_pow (by linarith only [hx] : -2 ≤ x) M)
      linarith only [h]
    have hp := pow_nonneg (sub_nonneg.mpr he) M
    have hv : (1-x)^M * (4*(r:ℝ)) ≤ 1 := by
      apply le_trans (mul_le_mul_of_nonneg_left ha hp)
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr he) (by positivity))
        (by nlinarith only [sq_nonneg x])
    exact sub_le_sub_left ((le_div_iff₀ (by positivity : 0 < 4*(r:ℝ))).mpr hv) 1
  · exact (portionBounds hr).2.trans ((le_sub_self_iff _).mpr (hm.pow_nonpos (sub_nonpos.mpr he)))

theorem tensorStrong (hr : 0 < r) (hm : Odd M) {t : Parts} (ht : posList t)
    (h : ∀ x ∈ t, 4*(r:ℝ) ≤ (M:ℝ)*x) : (portion r)^t.length ≤ t.prod * tensor M t := by
  induction t with
  | nil => simp [tensor]
  | cons x t ih =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp h
    have hp := ht x List.mem_cons_self
    have hv := geomStrong hr hm hp hx
    have hu := ih (fun y hy => ht y (List.mem_cons_of_mem _ hy)) hl
    rw [List.length_cons,pow_succ',List.prod_cons,
      show tensor M (x::t) = geom M x*tensor M t by simp [tensor],mul_mul_mul_comm x]
    exact mul_le_mul hv hu (pow_nonneg (portionBounds hr).1 _) ((portionBounds hr).1.trans hv)

theorem probeStrong (hr : 0 < r) (hm : Odd M) {t : Parts} (ht : posList t) (hl : t.length ≤ r)
    (h : ∀ x ∈ t, 4*(r:ℝ) ≤ (M:ℝ)*x) : (1/2:ℝ) ≤ t.prod * Geo.probe M t := by
  have hu := pow_le_pow_left₀ (pow_nonneg (portionBounds hr).1 _) (tensorStrong hr hm ht h) 2
  rw [← pow_mul,mul_comm t.length,mul_pow] at hu
  rw [Geo.probe,← mul_assoc,← sq]
  exact (portionPower hr).trans ((pow_le_pow_of_le_one (portionBounds hr).1
    (portionBounds hr).2 (Nat.mul_le_mul_left 2 hl)).trans hu)

#print axioms portionPower
#print axioms geomStrong
#print axioms probeStrong

end EHReflect.Resolution.Speed
