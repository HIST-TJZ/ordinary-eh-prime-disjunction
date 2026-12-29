import EHReflect.K91FrozenPaid
noncomputable section
namespace EHReflect

theorem localYoung91 {C x y : ℝ} (hC : 0≤C) (hx : 0≤x) (hy : 0<y) :
    Real.sqrt (C*x)≤y*x+C/(4*y) := by
  have hA := sq_nonneg (Real.sqrt (C*x)-2*y*x)
  have hSq := Real.sq_sqrt (mul_nonneg hC hx)
  by_cases h0 : x=0
  · subst x
    simp only [mul_zero,Real.sqrt_zero,zero_add]
    positivity
  have hxp : 0<x := lt_of_le_of_ne hx (Ne.symm h0)
  have h1 : Real.sqrt (C*x)*(4*y*x)≤(y*x+C/(4*y))*(4*y*x) := by
    calc
      _ ≤ C*x+4*y^2*x^2 := by nlinarith only [hA,hSq]
      _ = _ := by field_simp [hy.ne'] <;> ring
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem localGate91 {B I : ℝ} (hB : 0≤B) (hI : 0≤I)
    (h : (64935:ℝ)/1000≤36107/1000+
      Real.sqrt (285*(B+25*I))+Real.sqrt (239*(B+649*I))+
      Real.sqrt (10492*(B+90090*I))) :
    41/1000≤B+54325*I := by
  have h2 := localYoung91 (C:=285) (x:=B+25*I) (y:=80) (by norm_num) (by positivity) (by norm_num)
  have h4 := localYoung91 (C:=239) (x:=B+649*I) (y:=59) (by norm_num) (by positivity) (by norm_num)
  have hF := localYoung91 (C:=10492) (x:=B+90090*I) (y:=210) (by norm_num) (by positivity) (by norm_num)
  nlinarith only [h,h2,h4,hF,hI]

#print axioms localGate91
end EHReflect
