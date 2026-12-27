import EHReflect.GeoTensor

/-! Elementary truncated inverse bounds, including the possibility of a normalized coordinate larger than one. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {M : ℕ} {x : ℝ}

theorem geomMul (M : ℕ) (x : ℝ) : x * geom M x = 1 - (1-x)^M := by
  simpa only [geom, sub_sub_cancel,mul_comm] using geom_sum_mul_neg (1-x) M

theorem geomBounds (M : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ geom M x ∧ geom M x ≤ M ∧ x * geom M x ≤ 1 := by
  have ha := sub_nonneg.mpr hx.2
  refine ⟨sum_nonneg fun _ _ => pow_nonneg ha _,?_,?_⟩
  · have hh := sum_le_sum (s:=range M)
      (fun j _ => pow_le_one₀ ha (sub_le_self _ hx.1) (n:=j))
    simpa only [geom,sum_const,card_range,nsmul_eq_mul,mul_one] using hh
  · rw [geomMul]
    exact sub_le_self _ (pow_nonneg ha _)

theorem geomLower (hm : Odd M) (hx : 0 < x) (h : 1 ≤ (M:ℝ)*x) :
    1/2 ≤ x * geom M x := by
  rw [geomMul]
  rcases le_total x 1 with he|he
  · have ha : 2 ≤ (1+x)^M := by
      apply le_trans _ (one_add_mul_le_pow (by linarith only [hx] : -2 ≤ x) M)
      linarith only [h]
    have hp := pow_nonneg (sub_nonneg.mpr he) M
    have hv : (1-x)^M * 2 ≤ 1 := by
      apply le_trans (mul_le_mul_of_nonneg_left ha hp)
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr he) (by positivity))
        (by nlinarith only [sq_nonneg x])
    linarith only [hv]
  · linarith only [hm.pow_nonpos (sub_nonpos.mpr he)]

theorem tensorLower (hm : Odd M) {t : Parts} (ht : posList t)
    (h : ∀ x ∈ t, 1 ≤ (M:ℝ)*x) : (1/2:ℝ)^t.length ≤ t.prod * tensor M t := by
  induction t with
  | nil => simp [tensor]
  | cons x t ih =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp h
    have hp := ht x List.mem_cons_self
    have hv := geomLower hm hp hx
    have hu := ih (fun y hy => ht y (List.mem_cons_of_mem _ hy)) hl
    rw [List.length_cons,pow_succ',List.prod_cons,
      show tensor M (x::t) = geom M x*tensor M t by simp [tensor],mul_mul_mul_comm x]
    exact mul_le_mul hv hu (by positivity) ((by norm_num : (0:ℝ) ≤ 1/2).trans hv)

theorem probeLower (hm : Odd M) {t : Parts} (ht : posList t)
    (h : ∀ x ∈ t, 1 ≤ (M:ℝ)*x) : (1/4:ℝ)^t.length ≤ t.prod * probe M t := by
  have hu := pow_le_pow_left₀ (by positivity) (tensorLower hm ht h) 2
  rw [← pow_mul,mul_comm t.length,pow_mul,show (1/2:ℝ)^2 = 1/4 by norm_num,mul_pow] at hu
  rw [probe,← mul_assoc,← sq]
  exact hu

theorem probeNN (M : ℕ) (t : Parts) (ht : posList t) : 0 ≤ probe M t :=
  mul_nonneg (pos_product ht).le (sq_nonneg _)

theorem tensorUpper (M : ℕ) {t : Parts} (ht : inBox t) :
    0 ≤ tensor M t ∧ probe M t ≤ tensor M t := by
  induction t with
  | nil => simp [probe,tensor]
  | cons x t ih =>
    obtain ⟨hx,_,hu⟩ := geomBounds M (ht x List.mem_cons_self)
    obtain ⟨hv,hw⟩ := ih (fun y hy => ht y (List.mem_cons_of_mem _ hy))
    rw [show tensor M (x::t) = geom M x*tensor M t by simp [tensor]]
    refine ⟨mul_nonneg hx hv,?_⟩
    have ha := mul_le_of_le_one_left hx hu
    rw [show probe M (x::t) = (x*geom M x*geom M x)*probe M t by
      simp only [probe,tensor,List.map_cons,List.prod_cons];ring]
    exact mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg
      (ht x List.mem_cons_self).1 hx) hx) |>.trans (mul_le_mul_of_nonneg_right ha hv)

#print axioms geomLower
#print axioms probeLower
#print axioms tensorUpper

end EHReflect.Resolution.Geo
