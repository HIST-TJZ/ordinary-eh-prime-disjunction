import EHReflect.GridJensen

/-! The geometric test pays for the inverse product by lowering each lattice exponent exactly once. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution.Geo Limit MeasureTheory Filter Set

variable {D M n : ℕ} {w : Word} {t : Parts}

theorem tensor_pay (M : ℕ) (ht : inBox t) :
    0 ≤ probe M t ∧ t.prod * probe M t ≤ 1 := by
  induction t with
  | nil => simp [probe,tensor]
  | cons x t ih =>
    have hx := ht x List.mem_cons_self
    obtain ⟨hh,_,hu⟩ := geomBounds M hx
    obtain ⟨hv,hw⟩ := ih ht.tail
    have hm := mul_nonneg hx.1 hh
    have he : probe M (x::t) = (x * geom M x * geom M x)*probe M t := by
      simp only [probe,tensor,List.map_cons,List.prod_cons];ring
    rw [he,List.prod_cons]
    constructor
    · exact mul_nonneg (mul_nonneg hm hh) hv
    · rw [show x*t.prod*(x*geom M x*geom M x*probe M t) =
          (x*geom M x)^2*(t.prod*probe M t) by ring]
      exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans
        (by rw [mul_one];exact pow_le_one₀ hm hu)

theorem lowered (M : ℕ) (w : Word) (ht : inBox t) (hl : t.length=w.length) :
    (higher w).prod * (mon (higher w) t * probe M t) ≤ mon w t := by
  rw [← mul_assoc,← raise_prod w t hl,mul_assoc]
  exact mul_le_of_le_one_right (mon_bounds w ht).1 (tensor_pay M ht).2

theorem mono_norm (hl : w.length=n+1) (hg : grade w = D) (hp : 0 < D) :
    (D.factorial:ℝ)*(∫ t, mon w t ∂simplex n 1) = D := by
  have h := unit_moment (by omega : 0 < w.length)
  simp only [integralMom,weight,raw,unitDensity,mul_one,hl,hg,Nat.add_sub_cancel] at h
  have he : D.factorial = D*(D-1).factorial := by
    simpa [Nat.sub_add_cancel hp] using Nat.factorial_succ (D-1)
  rw [he,Nat.cast_mul,mul_assoc,h,mul_one]

theorem pay (M : ℕ) (hp : 0 < D) (F : ℕ → ℝ) (hw : w ∈ counts (n+1) D) :
    ((D.factorial:ℝ)*(fd w F)^2)*(∫ t, mon w t * probe M t ∂simplex n 1) ≤
      D * sq F w := by
  by_cases hz : 0 ∈ w
  · simp [sq,fd_null w F hz]
  obtain ⟨u,rfl⟩ := lower hz
  obtain ⟨hl,hg⟩ := mem.mp hw
  rw [higher_len] at hl
  rw [higher_sum] at hg
  have hi : STest (n+1) (mon u) := by rw [← hl];exact mon_test _
  have hj : STest (n+1) (mon (higher u)) := by rw [← hl,← higher_len u];exact mon_test _
  have he : ((higher u).prod:ℝ)*(∫ t, mon (higher u) t * probe M t ∂simplex n 1)
      ≤ ∫ t, mon u t ∂simplex n 1 := by
    rw [← integral_const_mul]
    apply integral_mono_ae
      (((hj.mul (continuous_STest (probeCont M) _)).integrable le_rfl).const_mul _)
      (hi.integrable le_rfl)
    filter_upwards [simplex_box n (s:=1) le_rfl] with t ht
    exact lowered M _ ht.2 (ht.1.trans hl.symm)
  rw [sq,← mul_div_assoc,le_div_iff₀ (higher_prod _)]
  calc
    _ = (fd (higher u) F)^2*((D.factorial:ℝ)*
          ((higher u).prod*(∫ t, mon (higher u) t * probe M t ∂simplex n 1))) := by ring
    _ ≤ _ := by
      have hx := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg D.factorial)
      rw [mono_norm hl hg hp] at hx
      exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_eq (mul_comm _ _)

#print axioms tensor_pay
#print axioms lowered
#print axioms mono_norm
#print axioms pay
end EHReflect.Grid
