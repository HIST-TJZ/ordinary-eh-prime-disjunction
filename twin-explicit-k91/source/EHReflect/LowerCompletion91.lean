import EHReflect.LowerCore91
import EHReflect.WideAll91
import EHReflect.RealPowers
noncomputable section
namespace EHReflect.Arithmetic.Lower91
open Short Finset Limit Moments MeasureTheory Filter Topology

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} {o : Mode}
    {F : ℝ→ℝ} {b δ h D H : ℝ} {d : Parts→ℝ}

theorem common_bounds (hS : Tendsto S u atTop) (hF : GenericShield224.Profile F)
    (hb : 0<b) (hb' : b≤1) (hD : energy497 F<D) :
    0≤GenericShield224.common u S F b ∧ GenericShield224.common u S F b≤D/b := by
  have hl := GenericShield224.common_limit hS hF hb hb'
  have he := hS.eventually (GenericShield224.norm_fixed hF hb hb' le_rfl (sub_pos.mpr hD))
  have hE : energy497 F+(D-energy497 F)=D := by ring
  have hp : ∀ᶠ i in u,0≤paired (S i) b F := he.mono fun i hi=>by
    rw [← GenericShield224.norm_eq]
    exact hi.1
  have hq : ∀ᶠ i in u,paired (S i) b F≤D/b := he.mono fun i hi=>by
    rw [← GenericShield224.norm_eq]
    exact hE ▸ hi.2
  exact ⟨ge_of_tendsto hl hp,le_of_tendsto hl hq⟩

theorem sharp_moments
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hF : GenericShield224.Profile F)
    (hD : 0<D) (hFD : energy497 F<D) (hδ : 0<δ) (hb : 0<b) (hb' : b≤1)
    (hh : 0<h) (hspan : 2*b+o.loss+δ≤h)
    (h2L : Wide291.L*h≤1) (h3L : Wide391.L*h≤1)
    (h2R : D*DirectMark224.rate (Wide291.w h) Wide291.lam0 (Wide291.lam1 h) ((398/100)/h) ((382/10)/h^3)<10*D/h)
    (h3R : D*DirectMark224.rate (Wide391.w h) Wide391.lam0 (Wide391.lam1 h) ((398/100)/h) ((382/10)/h^3)<10*D/h)
    (hH : 16*(b+o.loss)≤H) (hroom : (856/100)*h≤H)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u,GoodBase (S i))
    (hFamily : Family u (samplesGeneric (fun i=>o.row (board (S i))) o.a o.c F b (b+o.loss)) (10*D/b) d)
    (hs : unitRows u (fun i=>o.row (board (S i))) o.a) :
    Almost (fun t=>H<firstVal t →
      |quad (GenericShield224.common u S F b) d t|≤10*D*h/b ∧
      |cubic (GenericShield224.common u S F b) d t|≤10*D*h^2/b) := by
  let M := GenericShield224.common u S F b
  have hspos := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  intro n
  have h1 : ∀ᵐ t ∂simplex n 1,H<firstVal t→|quad M d t|≤10*D*h/b := by
    apply abs_local (quad_test hFamily.tests M n) firstVal_cont H
    intro g hg hn hz
    apply tendsto_upper (quadratic hFamily hs hspos n hg (fun t ht=>hz t (ht.trans hH)) M).abs
    intro ε heps
    have hm := Wide291.margin hF hFD he hδ hb hb' hh h2L ho hspan h2R n hg hn
      (fun t ht=>hz t (ht.trans hroom)) hS hX heps
    filter_upwards [hm] with i hi
    rw [Mode.count_quadGeneric ho,Mode.moment_trueGeneric,← quad_power]
    simpa [Wide291.truePay,pow_one,M] using hi
  have h2 : ∀ᵐ t ∂simplex n 1,H<firstVal t→|cubic M d t|≤10*D*h^2/b := by
    apply abs_local (cubic_test hFamily.tests M n) firstVal_cont H
    intro g hg hn hz
    apply tendsto_upper (cubical hFamily hs hspos n hg (fun t ht=>hz t (ht.trans hH)) M).abs
    intro ε heps
    have hm := Wide391.margin hF hFD he hδ hb hb' hh h3L ho hspan h3R n hg hn
      (fun t ht=>hz t (ht.trans hroom)) hS hX heps
    filter_upwards [hm] with i hi
    rw [Mode.count_cubeGeneric ho,Mode.moment_trueGeneric,← cube_power]
    simpa [Wide391.truePay,M] using hi
  filter_upwards [h1,h2] with t ht hu hy
  exact ⟨ht hy,hu hy⟩

theorem old_completion
    (ho : o.Allowed) (hb : 0<b) (hD : 0<D)
    (hF : GenericShield224.Profile F) (hb' : b≤1) (hFD : energy497 F<D)
    (hS : Tendsto S u atTop) (hh : 0<h) (hcut : h≤cutoff b o.loss)
    (hH : H<100*cutoff b o.loss)
    (hFamily : Family u (samplesGeneric (fun i=>o.row (board (S i))) o.a o.c F b (b+o.loss)) (10*D/b) d)
    (hM : Almost (fun t=>H<firstVal t →
      |quad (GenericShield224.common u S F b) d t|≤10*D*h/b ∧
      |cubic (GenericShield224.common u S F b) d t|≤10*D*h^2/b)) :
    Completion d (GenericShield224.common u S F b) b o.loss (10*D) := by
  have hm := common_bounds hS hF hb hb' hFD
  refine ⟨hFamily.tests,hFamily.symm,fun _=>Eventually.of_forall fun t=>(hFamily.bounds t).1,
    fun _=>Eventually.of_forall (fun t=>?_ ),?_⟩
  · have hd := hFamily.bounds t
    have hmain : GenericShield224.common u S F b≤10*D/b := hm.2.trans
      (div_le_div_of_nonneg_right (by linarith) hb.le)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro n
  filter_upwards [hM n] with t ht hy
  have hg := ht (hH.trans_le hy)
  have hco : 0≤10*D := by positivity
  exact ⟨hg.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcut hco) hb.le),
    hg.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hcut 2) hco) hb.le)⟩

#print axioms sharp_moments
#print axioms old_completion
end EHReflect.Arithmetic.Lower91
