import EHReflect.K91OrientedSlab
noncomputable section
namespace EHReflect.Resolution.K91Hybrid

/-! Oriented rank-three face: after fixing x in (d,2d], the thin product set
lies in two small endpoint rectangles, without a union over the x choices. -/
theorem face_small_side91 {d t e x y z : ℝ}
    (hd : 0<d) (ht : 0≤t) (he : 0≤e)
    (hs : 0<1-2*d-e) (hsmall : t < d*(2/9)*(1-2*d-e)^2)
    (hx : d≤x) (hx2 : x≤2*d) (hy : 0≤y) (hz : 0≤z)
    (hun : |x+y+z-1|≤e) (hp : x*y*z≤t) :
    y≤3*t/(2*d*(1-2*d-e)) ∨ z≤3*t/(2*d*(1-2*d-e)) := by
  let s : ℝ := 1-2*d-e
  have hys : s≤y+z := by
    unfold s
    linarith only [(abs_le.mp hun).1,hx2]
  have hs0 : 0<s := hs
  have hxyz : d*(y*z)≤t := by
    have h := mul_le_mul_of_nonneg_right hx (mul_nonneg hy hz)
    linarith only [h,hp]
  have h : y≤s/3 ∨ z≤s/3 := by
    by_contra! hb
    have hprod := mul_nonneg (sub_nonneg.mpr hb.1.le) (sub_nonneg.mpr hb.2.le)
    have hmul := mul_le_mul_of_nonneg_left hys (show 0≤s/3 by positivity)
    have hl : (2/9:ℝ)*s^2≤y*z := by nlinarith only [hprod,hmul]
    have h' := mul_le_mul_of_nonneg_left hl hd.le
    exact (not_lt_of_ge (h'.trans hxyz)) (by simpa only [←mul_assoc,s] using hsmall)
  by_cases hyz : y≤z
  · left
    have hy' : y≤s/3 := h.elim id (fun h=>hyz.trans h)
    have hz' : (2/3:ℝ)*s≤z := by
      calc
        (2/3:ℝ)*s = s-s/3 := by ring
        _ ≤ s-y := sub_le_sub_left hy' s
        _ ≤ z := sub_le_iff_le_add.mpr (by simpa only [add_comm] using hys)
    apply (le_div_iff₀ (by positivity : 0<2*d*s)).mpr
    have hh := mul_le_mul_of_nonneg_left hz' (show 0≤d*y by positivity)
    calc
      y*(2*d*s) = 3*(d*y*((2/3:ℝ)*s)) := by ring
      _ ≤ 3*(d*y*z) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = 3*(d*(y*z)) := by ring
      _ ≤ 3*t := mul_le_mul_of_nonneg_left hxyz (by norm_num)
  · right
    have hzy : z≤y := (lt_of_not_ge hyz).le
    have hz' : z≤s/3 := h.elim (fun h=>hzy.trans h) id
    have hy' : (2/3:ℝ)*s≤y := by
      calc
        (2/3:ℝ)*s = s-s/3 := by ring
        _ ≤ s-z := sub_le_sub_left hz' s
        _ ≤ y := sub_le_iff_le_add.mpr hys
    apply (le_div_iff₀ (by positivity : 0<2*d*s)).mpr
    have hh := mul_le_mul_of_nonneg_left hy' (show 0≤d*z by positivity)
    calc
      z*(2*d*s) = 3*(d*z*((2/3:ℝ)*s)) := by ring
      _ ≤ 3*(d*z*y) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = 3*(d*(y*z)) := by ring
      _ ≤ 3*t := mul_le_mul_of_nonneg_left hxyz (by norm_num)

#print axioms face_small_side91
end EHReflect.Resolution.K91Hybrid
