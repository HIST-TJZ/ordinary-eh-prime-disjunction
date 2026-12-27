import EHReflect.HybridProfileEnergy91
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Set MeasureTheory Filter Topology Short

def SBound : ℝ := 2*(Hcap 0+3*Hcap 1+3*Hcap 2+Hcap 3)
def CH : ℝ := (11/4)^5*(SBound/3)^2
def CH1 : ℝ := (11/4)^5*(10*SBound/6)^2
def c0Bound : ℝ := 8*(12/5)*CH+8*81*2412*20*(2/10^35)
def c1Bound : ℝ := 8*((5664/5)*CH+16*CH1)
theorem energy_S :
    (∫ x,(Heven x)^2)+3*(∫ x,(deriv Heven x)^2)+3*(∫ x,(deriv (deriv Heven) x)^2)+
    (∫ x,(deriv (deriv (deriv Heven)) x)^2)≤SBound := by
  have h0 : Heven=HjEven 0 := by funext x;simp [Heven,HjEven,Hj0]
  have h1 := (Heven_cap (j:=0) (by decide)).2
  have h2 := (Heven_cap (j:=1) (by decide)).2
  have h3 := (Heven_cap (j:=2) (by decide)).2
  have h4 := (Heven_cap (j:=3) (by decide)).2
  rw [Heven_deriv3,Heven_deriv2,Heven_deriv1,h0]
  unfold SBound
  linarith only [h1,h2,h3,h4]
theorem c0_le : c0Bound≤5/10^13 := by norm_num [c0Bound,CH,SBound,Hcap]
theorem c1_le : c1Bound≤32/10^11 := by norm_num [c1Bound,CH,CH1,SBound,Hcap]

#print axioms energy_S
#print axioms c0_le
#print axioms c1_le
end EHReflect.Arithmetic.Hybrid91
