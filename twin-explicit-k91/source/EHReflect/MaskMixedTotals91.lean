import EHReflect.MaskMixedSmallRows91
noncomputable section
namespace EHReflect.MaskFourier91
open EHReflect.H4Color91 EHReflect.MaskRenewal91 EHReflect.Arithmetic.Hybrid91
open MeasureTheory Filter Set Finset
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 20000
theorem Hsmall_total {u b : ℝ} (hu : 0<u) (hub : u≤b) (hb' : b<1) (N : ℕ) :
    (∑ n∈range N,natInt n u 1 (mixedH u b))≤((12/5)/b+5664/5)*CH+16*CH1 := by
  have hb:=hu.trans_le hub
  have h := mixed_envelope_nonempty91 (N:=N) hu hub (mixedH_test hu b) (mixedH_symm u b) (mixedH_nn hu b)
    (smallH_test b) (fun l=>by unfold smallH;positivity) (mixedH_comp hu hub)
  simp_rw [allSmall_Hrow hb] at h
  unfold envelope at h
  rw [poly_small_sum hu hb N (smallH_test b)] at h
  have h0 : smallSum N u b 0 (smallH b)≤CH := by simpa [smallH,Hscaled] using Hsmall_bound hu hb hb' N 0 (by decide)
  have h2 : smallSum N u b 2 (smallH b)≤16*b*CH := by simpa [smallH,Hscaled] using Hsmall_bound hu hb hb' N 2 (by decide)
  have h3 : smallSum N u b 3 (smallH b)≤264*b^2*CH := by simpa [smallH,Hscaled] using Hsmall_bound hu hb hb' N 3 (by decide)
  have hA := allSmall_total hu hb hb' N
  refine h.trans ((add_le_add hA (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by positivity))) (mul_le_mul_of_nonneg_left h3 (by positivity)))).trans_eq ?_)
  field_simp
  ring

def e80 : ℝ := Real.exp (-80)
def eEnvelope (b v : ℝ) := 480*e80/b+0*v+120*e80/b^2*v^2

theorem eEnv_test (b : ℝ) (n : ℕ) : STest n (fun l=>eEnvelope b l.sum) := by
  unfold eEnvelope
  have hid : OneTest (id : ℝ→ℝ) := ⟨measurable_id,1,zero_le_one,fun x hx=>by simpa [abs_of_nonneg hx.1] using hx.2⟩
  have he : wordSum (id : ℝ→ℝ) = (fun l : Parts => l.sum) := by
    funext l
    unfold wordSum
    simp
  have hsumtest : STest n (fun l=>l.sum) := by rw [←he]; exact hid.sum n
  exact ((STest.const _ _).add ((STest.const _ _).mul hsumtest)).add ((STest.const _ _).mul (hsumtest.pow 2))

theorem eEnv_bound {b : ℝ} (hb : 0<b) (N : ℕ) {v : ℝ} (hv : 0≤v) :
    (∑ n∈range N,natInt n b (1-v) (W4 b 20))≤eEnvelope b v := by
  have hs : 1-v≤1 := by linarith
  by_cases h : v≤1/2
  · have hW := W4_high hb (by norm_num : (1:ℝ)≤20) (by linarith : 1/2≤1-v) hs N
    unfold eEnvelope e80
    norm_num at hW
    exact hW.trans (by nlinarith only [show 0≤120*Real.exp (-80)/b^2*v^2 by positivity])
  · have hW := W4_low hb (by norm_num : (1:ℝ)≤20) hs N
    have hh : 1≤4*v^2 := by nlinarith only [lt_of_not_ge h,sq_nonneg (v-1/2)]
    unfold eEnvelope e80
    norm_num at hW
    refine hW.trans ?_
    calc
      _=(30*Real.exp (-80)/b^2)*1 := by ring
      _≤(30*Real.exp (-80)/b^2)*(4*v^2) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 120*Real.exp (-80)/b^2*v^2 := by ring
      _≤_ := by
        have h0 : 0≤480*Real.exp (-80)/b := by positivity
        simp only [zero_mul,add_zero]
        linarith only [h0]

theorem Esmall_total {u b : ℝ} (hu : 0<u) (hub : u≤b) (hb' : b<1) (N : ℕ) :
    (∑ n∈range N,natInt n u 1 (mixedE u b))≤2412*20*Real.exp (-80)/b := by
  have hb:=hu.trans_le hub
  have h := mixed_general_envelope91 (N:=N) hu hub (mixedE_test hu hb) (mixedE_symm u b) (mixedE_nn hu b)
    (smallE_test hb) (fun l=>by unfold smallE;positivity) (W4_test hb (by norm_num)) (eEnv_test b)
    (fun v hv=>eEnv_bound hb N hv) (mixedE_comp hu hub)
  simp_rw [allSmall_Erow,sum_const_zero,zero_add] at h
  unfold eEnvelope at h
  rw [poly_small_sum hu hb N (smallE_test hb)] at h
  have h0 : smallSum N u b 0 (smallE b)≤60 := expo_small0 hu hb hb' N
  have h3 : smallSum N u b 3 (smallE b)≤90*b^2 := expo_small2 hu hb hb' N
  simp only [zero_mul,add_zero] at h
  have hB := h.trans (add_le_add (mul_le_mul_of_nonneg_left h0 (by unfold e80;positivity))
    (mul_le_mul_of_nonneg_left h3 (by unfold e80;positivity)))
  have he : 0≤e80 := Real.exp_nonneg _
  calc
    _≤28800*e80/b+10800*e80 := hB.trans_eq (by field_simp;ring)
    _≤39600*e80/b := by
      have hT : 10800*e80≤10800*e80/b := (le_div_iff₀ hb).mpr
        (by simpa using mul_le_mul_of_nonneg_left hb'.le (by positivity : 0≤10800*e80))
      exact (add_le_add_left hT _).trans_eq (by ring)
    _≤_ := by unfold e80;apply div_le_div_of_nonneg_right _ hb.le;gcongr;norm_num


#print axioms Hsmall_total
#print axioms Esmall_total
end EHReflect.MaskFourier91
