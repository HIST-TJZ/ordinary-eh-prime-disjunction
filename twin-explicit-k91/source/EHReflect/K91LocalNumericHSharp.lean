import EHReflect.K91LocalNumericGate
noncomputable section
namespace EHReflect

theorem localGate91HSharp {B I : ℝ} (hB : 0≤B) (hI : 0≤I)
    (h : (64935:ℝ)/1000≤36160/1000+
      Real.sqrt (285*(B+25*I))+Real.sqrt (239*(B+649*I))+
      Real.sqrt (10492*(B+90090*I))) :
    41/1000≤B+54325*I := by
  have h2 := localYoung91 (C:=285) (x:=B+25*I) (y:=80) (by norm_num) (by positivity) (by norm_num)
  have h4 := localYoung91 (C:=239) (x:=B+649*I) (y:=59) (by norm_num) (by positivity) (by norm_num)
  have hF := localYoung91 (C:=10492) (x:=B+90090*I) (y:=210) (by norm_num) (by positivity) (by norm_num)
  nlinarith only [h,h2,h4,hF,hI]


#print axioms localGate91
#print axioms localGate91HSharp
end EHReflect
