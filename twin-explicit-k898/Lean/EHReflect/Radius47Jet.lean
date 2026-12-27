import EHReflect.Radius47Combine
import EHReflect.RadiusChange
import EHReflect.Radius47JetEarly

noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Set Moments Grid Four Mirror Leibniz

theorem residual_bend {D : ℕ} (hd : 2^81 ≤ D) {F : ℝ → ℝ}
    (h : Jet (Icc 0 1) 4 (2^52) F) :
    Bend (Grid.miss D F) (1/2^22) := by
  have hj := residual2 hd h
  exact ⟨hj.next.1,⟨hj.next.2.next.1,hj.next.2.next.2.bound⟩⟩

#print axioms residual_bend
end EHReflect.Resolution.Radius
