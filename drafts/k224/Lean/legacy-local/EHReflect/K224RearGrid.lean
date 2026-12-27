import EHReflect.K224RearJoin
noncomputable section
namespace EHReflect.Resolution.K224
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments Moments.Completion
open EHReflect.Moments.K497
open ABudget (bridgePositive forwardBudget productMass_exact)

theorem rearCap16_nn {s k : ℝ} (hs : 0≤s) (hk : 0≤k) (m N : ℕ) :
    0≤rearCap16 s k m N := by
  unfold rearCap16
  have hmax := le_trans (show (0:ℝ)≤32*k by positivity) (le_max_left (32*k) (16*k+2*k*k*(1+7/10*m-27/10)))
  positivity

theorem rearCap16_mono {s k : ℝ} (hs : 0≤s) (m : ℕ) {N P : ℕ} (hNP : N≤P) :
    rearCap16 s k m N≤rearCap16 s k m P := by
  unfold rearCap16
  gcongr

theorem joinedPositive224_grid {a c : Parts→ℝ} {M A b d k : ℝ} {D : ℕ}
    (hb : 0<b) (hb1 : b≤1/2) (hd : 0<d) (hd1 : d≤1/256)
    (hA : 0≤A) (hk : 0≤k) (hk' : k≤8)
    (hD : 1≤(2:ℝ)^D*(b+2*d)) (hsmall : 16*(b+2*d)<1)
    (ha : Completion a M b 0 A) (hs : c [1]*switchWindow d=switchMoment a d)
    (hc : Completion c M b (2*d) A)
    (hm : Almost (fun t => 16*(b+2*d)<firstVal t →
      |quad M c t|≤A*k*(b+2*d)/b ∧ |cubic M c t|≤A*k^2*(b+2*d)^2/b))
    {w : Word} (hlen : 0<w.length) (hpos : 0∉w) (ho : Even w.length)
    {N G : ℕ} (hN : grade w≤N) (hu : Up 2 (grade w:ℝ) G) :
    integralMom c w≤3*(N:ℝ)^2*(A*(b+2*d)^2/b)*rearCap16 (b+2*d) k D N*
      (((w.length:ℝ)-1)*(w.length/2+1+4*(7/10:ℝ)*G))+
      (256/253)*forwardBudget A*b*(2+Real.log (1/b)) + 2*(∫ t,a t ∂simplex 2 1)/switchWindow d := by
  have hr := joinedPositive224 hb hb1 hd hd1 hA hk hk' hD hsmall ha hs hc hm hlen hpos ho hu
  have hlen' : (1:ℝ)≤w.length := by exact_mod_cast hlen
  have hlen0 : 0≤(w.length:ℝ)-1 := sub_nonneg.mpr hlen'
  have hN' : (grade w:ℝ)≤N := by exact_mod_cast hN
  have hmon := rearCap16_mono (s:=b+2*d) (k:=k) (by positivity) D hN
  have hc0 := rearCap16_nn (s:=b+2*d) (by positivity) hk D (grade w)
  have hc1 := rearCap16_nn (s:=b+2*d) (by positivity) hk D N
  refine hr.trans ?_
  have hh : 3*(grade w:ℝ)^2*((w.length:ℝ)-1)*(w.length/2+1+4*(7/10:ℝ)*G)*
      (A*(b+2*d)^2/b)*rearCap16 (b+2*d) k D (grade w)≤
      3*(N:ℝ)^2*((w.length:ℝ)-1)*(w.length/2+1+4*(7/10:ℝ)*G)*
      (A*(b+2*d)^2/b)*rearCap16 (b+2*d) k D N := by gcongr
  linarith only [hh]
#print axioms joinedPositive224_grid
end EHReflect.Resolution.K224
