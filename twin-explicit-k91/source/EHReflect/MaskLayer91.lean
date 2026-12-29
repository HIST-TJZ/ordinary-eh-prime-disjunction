import EHReflect.MaskRenewalCap91
import Mathlib.Analysis.SpecialFunctions.Integrals
noncomputable section
namespace EHReflect.MaskRenewal91
open Finset Filter MeasureTheory Set Limit
open scoped Classical
set_option maxHeartbeats 1000000

def maxInv (b : ℝ) (l : Parts) : ℝ := 1/max b (greatest l)
def invRenew (m : ℕ) (b s : ℝ) := ∑ n∈range m,natInt n b s (maxInv b)
def layer (b : ℝ) (p : ℝ×Parts) : ℝ := density b p.2*cap p.1 p.2/p.1^2

theorem layer_meas (b : ℝ) : Measurable (layer b) := by
  unfold layer cap
  exact ((density_meas b).comp measurable_snd |>.mul
    (Measurable.ite (isClosed_le (greatest_cont.comp continuous_snd) continuous_fst).measurableSet measurable_const measurable_const)).div
    (((continuous_fst : Continuous (Prod.fst : ℝ×Parts→ℝ)).pow 2).measurable)

theorem layer_L1 {b s : ℝ} (hb : 0<b) (n : ℕ) :
    Integrable (layer b) ((volume.restrict (Ioc b s)).prod (simplex n s)) := by
  let μ := volume.restrict (Ioc b s)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  apply (integrable_const ((1/b)^(n+1)/b^2)).mono' (layer_meas b).aestronglyMeasurable
  have hx : ∀ᵐ p ∂μ.prod (simplex n s),p.1∈Ioc b s :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hl : ∀ᵐ p ∂μ.prod (simplex n s),p.2.length=n+1 :=
    Measure.quasiMeasurePreserving_snd.ae ((simplex_ae n s).mono fun _ h=>h.1)
  filter_upwards [hx,hl] with p h1 h2
  rw [layer,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg (density_nonneg hb _) (cap_nn _ _)) (sq_nonneg _))]
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (density_nonneg hb _) (by unfold cap;split <;> norm_num)) (sq_nonneg _)).trans
    ((div_le_div_of_nonneg_right (by rw [←h2];exact density_bound hb _) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hb) (by nlinarith [h1.1,sq_nonneg (p.1-b)])))

theorem integral_inv2 {a s : ℝ} (ha : 0<a) (hs : a≤s) :
    (∫ x in a..s,(1:ℝ)/x^2)=1/a-1/s := by
  have hz : (0:ℝ)∉uIcc a s := by rw [uIcc_of_le hs];simp [not_le.mpr ha]
  have h := integral_zpow (a:=a) (b:=s) (n:=(-2:ℤ)) (Or.inr ⟨by decide,hz⟩)
  simp [zpow_neg,one_div] at h ⊢
  norm_num at h
  rw [div_eq_mul_inv,show ((-1:ℝ)⁻¹)=-1 by norm_num] at h
  convert h using 1 <;> ring

theorem layer_cap {b s : ℝ} (hb : 0<b) {l : Parts} (hM : b≤greatest l) (hMs : greatest l≤s) :
    (∫ x in b..s,cap x l/x^2)=1/greatest l-1/s := by
  have hpos : 0<greatest l := hb.trans_le hM
  have hbs : b≤s := hM.trans hMs
  have hi : IntervalIntegrable (fun x=>cap x l/x^2) volume b s := by
    apply intervalIntegrable_iff_integrableOn_Icc_of_le hbs |>.mpr
    apply (integrable_const (1/b^2)).mono'
    · exact ((Measurable.ite (isClosed_le continuous_const continuous_id).measurableSet measurable_const measurable_const).div
        (((continuous_id : Continuous (id : ℝ→ℝ)).pow 2).measurable)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (cap_nn _ _) (sq_nonneg _))]
    exact (div_le_div_of_nonneg_right (by unfold cap;split <;> norm_num) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hb) (by nlinarith [hx.1,sq_nonneg (x-b)]))
  have h1 : IntervalIntegrable (fun x=>cap x l/x^2) volume b (greatest l) :=
    hi.mono_set (by rw [uIcc_of_le hM,uIcc_of_le hbs];exact Icc_subset_Icc_right hMs)
  have h2 : IntervalIntegrable (fun x=>cap x l/x^2) volume (greatest l) s :=
    hi.mono_set (by rw [uIcc_of_le hMs,uIcc_of_le hbs];exact Icc_subset_Icc_left hM)
  have hz : (∫ x in b..greatest l,cap x l/x^2)=0 := by
    calc
      _ = (∫ x in b..greatest l,(0:ℝ)) := ?_
      _ = 0 := by simp
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x ∂volume,x≠greatest l := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx hmem
    rw [uIoc_of_le hM] at hmem
    rw [cap,if_neg (not_le.mpr (lt_of_le_of_ne hmem.2 hx)),zero_div]
  have he : (∫ x in greatest l..s,cap x l/x^2)=1/greatest l-1/s := by
    rw [←integral_inv2 hpos hMs]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hMs] at hx
    change cap x l/x^2=1/x^2
    rw [cap,if_pos hx.1]
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

theorem greatest_bound {l : Parts} {s : ℝ} (hp : posList l) (hs : l.sum=s) (hs0 : 0≤s) : greatest l≤s := by
  apply (greatest_le hs0).mpr
  intro x hx
  exact (List.single_le_sum (fun t ht=>(hp t ht).le) x hx).trans_eq hs

theorem density_nz_max {l : Parts} {b : ℝ} (hb : 0<b) (hne : l≠[]) (hd : density b l≠0) :
    b≤greatest l := by
  obtain ⟨x,t,rfl⟩:=List.exists_cons_of_ne_nil hne
  by_contra! h
  have hx : x≤b := (le_max_left _ _).trans h.le
  exact hd (by rw [density_cons,densityAtom,sieveGate,if_neg (not_lt.mpr hx),zero_mul])

theorem layer_rank {b s : ℝ} (hb : 0<b) (hbs : b≤s) (hs : s≤1) (n : ℕ) :
    natInt n b s (maxInv b)=natInt n b s (cap s)/s+
      ∫ x in b..s,natInt n b s (cap x)/x^2 := by
  have hpos : 0<s := hb.trans_le hbs
  have hL:=layer_L1 (s:=s) hb n
  have hswap := integral_integral_swap (f:=fun x l=>layer b (x,l)) hL
  -- pull the factorial outside both sides and use the exact pointwise layer identity
  unfold natInt
  simp only [div_eq_mul_inv]
  have hdiv : (∫ x in b..s,(∫ l,density b l*cap x l ∂simplex n s)*((n+1).factorial:ℝ)⁻¹*(x^2)⁻¹)=
      (∫ x in b..s,∫ l,layer b (x,l) ∂simplex n s)*((n+1).factorial:ℝ)⁻¹ := by
    rw [←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [show (∫ l,layer b (x,l) ∂simplex n s)=(∫ l,density b l*cap x l ∂simplex n s)*(x^2)⁻¹ from by simp [layer,div_eq_mul_inv,integral_mul_const]]
    ring
  rw [hdiv,intervalIntegral.integral_of_le hbs,hswap]
  rw [mul_right_comm (∫ l,density b l*cap s l ∂simplex n s) _ s⁻¹,←add_mul]
  congr 1
  have hi : Integrable (fun l=>density b l*cap s l) (simplex n s) := ((density_test hb _).mul (cap_test s _)).integrable hs
  rw [←integral_mul_const,←integral_add (hi.mul_const _) hL.integral_prod_right]
  apply integral_congr_ae
  filter_upwards [simplex_ae n s] with l hl
  have hMax := greatest_bound hl.2.1 hl.2.2 hpos.le
  have hcap : cap s l=1 := by simp [cap,hMax]
  rw [hcap,mul_one,show (∫ x,layer b (x,l) ∂volume.restrict (Ioc b s))=
      density b l*(∫ x in b..s,cap x l/x^2) from by rw [intervalIntegral.integral_of_le hbs,←integral_const_mul];apply integral_congr_ae; filter_upwards with x;unfold layer;ring]
  by_cases hz : density b l=0
  · simp [hz]
  have hM := density_nz_max hb (show l≠[] from by intro hh;rw [hh] at hl;simp at hl) hz
  rw [maxInv,max_eq_right hM,layer_cap hb hM hMax]
  ring

#print axioms layer_rank
end EHReflect.MaskRenewal91
