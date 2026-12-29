import EHReflect.K91OrientedSlab
noncomputable section
namespace EHReflect.Resolution.K91Hybrid
open Filter Topology MeasureTheory Finset Set Limit Short Moments
variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
theorem oriented_band_assemble91 {a : Parts→ℝ} {F : ℝ→ℝ}
    {b f d t tau lam L J E U V : ℝ}
    (h : Realizes u (fun i=>coarseColumn91 (R i) F b) 2 a)
    (ha : AllTests a) (hs : SymmetricTest a)
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (hb : 0<b) (hd : 0<d) (hu : 2*d≤1) (hlam : 0≤lam)
    (hf : 0<f) (hft : f≤tau) (ht : tau≤1)
    (hL : ∀ᶠ i in (u:Filter ι),(R i).eval ((orientedActive d t tau).indicator (marked first last f 2 (fun _=>1)))≤L)
    (hJ : ∀ᶠ i in (u:Filter ι),(R i).eval ((orientedActive d t tau).indicator (marked first last f 2 List.prod))≤J)
    (hE : ∀ᶠ i in (u:Filter ι),(R i).eval (fun w=>orientedGate d t tau w*(residualTest F b lam w)^4)≤E)
    (hU : ∀ ε>0, ∀ᶠ i in (u:Filter ι),(R i).eval ((orientedFace d t).indicator (coarsePayload F b))≤U+ε)
    (hV : ∀ᶠ i in (u:Filter ι),(R i).eval ((orientedTiny d t tau).indicator (coarsePayload F b))≤V) :
    ABudget.branchBand91 a d≤(3/2)*L+3*(2:ℝ)^59*J+(6/(2:ℝ)^59)*E+U+V := by
  let cap : ℝ := (3/2)*L+3*(2:ℝ)^59*J+(6/(2:ℝ)^59)*E+U+V
  have hlim := oriented_band_limit91 h ha hs hp hd hu
  by_contra! hc
  change cap<ABudget.branchBand91 a d at hc
  have he : 0<(ABudget.branchBand91 a d-cap)/2 := half_pos (sub_pos.mpr hc)
  have hev : ∀ᶠ i in (u:Filter ι),(R i).eval ((orientedBand d).indicator (coarsePayload F b))≤cap+(ABudget.branchBand91 a d-cap)/2 := by
    filter_upwards [hp,hL,hJ,hE,hU _ he,hV] with i pi li ji ei ui vi
    have hj := oriented_full_hybrid pi hb hlam hf hft ht li ji ei ui vi
    dsimp [cap] at hj ⊢
    linarith only [hj]
  have ho := le_of_tendsto hlim hev
  have hx : ABudget.branchBand91 a d-cap ≤ (ABudget.branchBand91 a d-cap)/2 :=
    (sub_le_iff_le_add).2 (by simpa only [add_comm] using ho)
  exact (not_lt_of_ge hx) (half_lt_self (sub_pos.mpr hc))
#print axioms oriented_band_assemble91
end EHReflect.Resolution.K91Hybrid
