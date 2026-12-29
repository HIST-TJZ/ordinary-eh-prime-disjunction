import EHReflect.MaskEndpointGeneric91
import EHReflect.MaskHybridInputs91
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Set Filter Finset EHReflect.Arithmetic.Hybrid91
open scoped FourierTransform Complex
set_option maxHeartbeats 200000
attribute [local irreducible] Heven SBound

def allSmallFun (u b : ℝ) (l : Parts) := smallGate b l*(Q (fun x=>Heven (x/b)) l)^4/max u (greatest l)

theorem endpoint_probe (l : Parts) (x : ℝ) : (Q Heven (l++[x]))^4≤16*SBound^2*Iprobe l := by
  exact endpoint_probe_abstract (H:=Heven) (S:=SBound) Hcast_cont Hcast_int Hcast_fourier_int Hcast_weight_int Hcast_energy l x
#print axioms endpoint_probe

theorem allSmall_total {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) (N : ℕ) :
    (∑ n∈range N,natInt n u 1 (allSmallFun u b))≤16*CH1 := by
  refine (allSmall_total_generic (H:=Heven) (S:=SBound) Heven_smooth.continuous endpoint_probe hu hb hb' N).trans_eq ?_
  unfold CH1 Econst
  ring
#print axioms endpoint_probe
#print axioms allSmall_total
end EHReflect.MaskFourier91
