import EHReflect.FractionMean

/-! Quantitative control of the inverse of the quartic map, including its two degenerate endpoints. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {r t z ε : ℝ}

theorem quartic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hx : z ≤ max a b) :
    |a-b| *z^3 ≤ |a^4-b^4| := by
  have h : z^3 ≤ (a+b)*(a^2+b^2) := by
    refine (pow_le_pow_left₀ hz hx 3).trans ?_
    rcases le_total a b with hh|hh
    · rw [max_eq_right hh]
      linarith only [show 0 ≤ a^3 by positivity,show 0 ≤ a*b^2 by positivity,
        show 0 ≤ b*a^2 by positivity]
    · rw [max_eq_left hh]
      linarith only [show 0 ≤ b^3 by positivity,show 0 ≤ a*b^2 by positivity,
        show 0 ≤ b*a^2 by positivity]
  rw [show a^4-b^4=(a-b)*((a+b)*(a^2+b^2)) by ring,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (a+b)*(a^2+b^2))]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem inverse (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hz : 0 ≤ z) (hm : z ≤ max (r*(1-t)) (t*(1-r))) :
    |r-t| *z^3 ≤ |V r-V t| := by
  have ha := mul_nonneg hr.1 (sub_nonneg.mpr ht.2)
  have hb := mul_nonneg ht.1 (sub_nonneg.mpr hr.2)
  have hd := denomPos r
  have he := denomPos t
  have hf : (r*(1-t))^4-(t*(1-r))^4 = (V r-V t)*(denom r*denom t) := by
    unfold V
    field_simp
    unfold denom
    ring
  have h₀ := quartic ha hb hz hm
  rw [show r*(1-t)-t*(1-r)=r-t by ring,hf,abs_mul,abs_of_pos (mul_pos hd he)] at h₀
  exact h₀.trans (mul_le_of_le_one_right (abs_nonneg _)
    (mul_le_one₀ (denomLe hr) he.le (denomLe ht)))

theorem inverseShort (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (he : 0 < ε) (hh : |V r-V t| ≤ 2*ε^4) : |r-t| ≤ 2*ε := by
  have hm : |r-t| ≤ max (r*(1-t)) (t*(1-r)) := by
    apply abs_le.mpr
    have h₁ := le_max_left (r*(1-t)) (t*(1-r))
    have h₂ := le_max_right (r*(1-t)) (t*(1-r))
    constructor
    · linarith only [h₂,mul_nonneg hr.1 (sub_nonneg.mpr ht.2)]
    · linarith only [h₁,mul_nonneg ht.1 (sub_nonneg.mpr hr.2)]
  have hv := (inverse hr ht (abs_nonneg _) hm).trans hh
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ (0:ℕ)) (by positivity)
  linarith only [hv,show 0 ≤ ε^4 by positivity]

theorem inverseEdge (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hh : |V r-V t| ≤ 2*ε^4) :
    |r-t| *(r*(1-r))^3 ≤ 2*ε^4 := by
  refine (inverse hr ht (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)) ?_).trans hh
  rcases le_total r t with h|h
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hr.2))
  exact le_max_of_le_left (mul_le_mul_of_nonneg_left (by linarith only [h]) hr.1)

#print axioms quartic
#print axioms inverse
#print axioms inverseShort
#print axioms inverseEdge
end EHReflect.Fractional
