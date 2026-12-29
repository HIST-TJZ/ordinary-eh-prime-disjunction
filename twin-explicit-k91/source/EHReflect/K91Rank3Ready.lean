import EHReflect.K91SmoothedProfiles
import EHReflect.K91BroadEnergyActual
import EHReflect.K91MajorBatch
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology
open DirectMark224

theorem rank3_ready91 {L : ℕ} (he : EHAt L) :
    ∃ B : ℝ, ∀ j : Fin 4, ∀ᶠ X in atTop,
      (absBatch91 X (1/100) 1 1 broadMixed91 j).Ready X
        (absM91 B (1/100) 1 1 j) (1/100+2*broadHi91)
        (absE91 (326/10) 142000 (1/100) 1 1 1 j) := by
  have hBs : ∀ x,broadHi91<x→broadMixed91 x=0 := fun x hx=>broadMixed_zero91 hx.le
  obtain ⟨B,hB⟩ := Four.smooth_cost (b:=broadHi91) broadMixed_smooth91 hBs 7
  refine ⟨B,?_⟩
  intro j
  exact absBatch_ready91 (eta:=1) he hB
    (fun x hx=>broadMixed_zero91 (by norm_num [broadHi91]; linarith))
    hBs (show energy497 broadMixed91≤326/10 from broadEnergy1_91)
    (show cumulative (deriv (deriv broadMixed91)) 1≤142000 from broadEnergy2_91)
    (by norm_num [broadHi91]) (by norm_num) (by norm_num [broadHi91])
    (by norm_num) one_pos one_pos one_pos j
#print axioms rank3_ready91
end EHReflect.Arithmetic
