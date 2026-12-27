import EHReflect.K224RearCap
import K497PositiveFine
noncomputable section
namespace EHReflect.Resolution.K224
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments Moments.Completion
open EHReflect.Moments.K497
open ABudget (bridgePositive forwardBudget productMass_exact)

theorem joinedPositive224 {a c : Parts→ℝ} {M A b d k : ℝ} {D : ℕ}
    (hb : 0<b) (hb1 : b≤1/2) (hd : 0<d) (hd1 : d≤1/256)
    (hA : 0≤A) (hk : 0≤k) (hk' : k≤8)
    (hD : 1≤(2:ℝ)^D*(b+2*d)) (hsmall : 16*(b+2*d)<1)
    (ha : Completion a M b 0 A) (hs : c [1]*switchWindow d=switchMoment a d)
    (hc : Completion c M b (2*d) A)
    (hm : Almost (fun t => 16*(b+2*d)<firstVal t →
      |quad M c t|≤A*k*(b+2*d)/b ∧ |cubic M c t|≤A*k^2*(b+2*d)^2/b))
    {w : Word} (hlen : 0<w.length) (hpos : 0∉w) (ho : Even w.length)
    {G : ℕ} (hu : Up 2 (grade w:ℝ) G) :
    integralMom c w≤3*(grade w:ℝ)^2*((w.length:ℝ)-1)*(w.length/2+1+4*(7/10:ℝ)*G)*
        (A*(b+2*d)^2/b)*rearCap16 (b+2*d) k D (grade w)+
      (256/253)*forwardBudget A*b*(2+Real.log (1/b)) + 2*(∫ t,a t ∂simplex 2 1)/switchWindow d := by
  have hh := rear16 hc hA hb (show 0≤2*d by positivity) hk hk' hsmall hD hm hlen hpos ho
    (by simpa only [zpow_natCast] using hu.hi)
  have he := bridgePositive hb hb1 hd hd1 hA ha hs
  linarith only [hh,he]
#print axioms joinedPositive224
end EHReflect.Resolution.K224
