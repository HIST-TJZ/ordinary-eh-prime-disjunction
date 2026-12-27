import K497Monomial
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Filter Set Topology intervalIntegral

def smallHead (h : ℝ) (t : Parts) : ℝ := if firstVal t ≤ h then 1 else 0

theorem smallHead_meas (h : ℝ) : Measurable (smallHead h) :=
  measurable_const.ite (measurableSet_le (coord_meas 0) measurable_const) measurable_const

theorem smallHead_tests (h : ℝ) : AllTests (smallHead h) := by
  intro n
  refine ⟨smallHead_meas h,1,zero_le_one,?_⟩
  intro t _ _
  unfold smallHead
  split <;> norm_num

theorem smallHead_nn (h : ℝ) (t : Parts) : 0≤smallHead h t := by unfold smallHead; split <;> norm_num

theorem normalized_smallHead (w : Word) (hw : 0<w.length) {h : ℝ} (hh : 0≤h) (hh' : h<1) :
    integralMom (smallHead h) w ≤ (grade w:ℝ)*h := by
  cases w with
  | nil => simp at hw
  | cons i l =>
    cases l with
    | nil =>
      unfold integralMom raw
      simp [simplex_atom zero_lt_one,smallHead,firstVal,not_le.mpr hh',grade,hh]
      positivity
    | cons j v =>
      let l : Word := j::v
      let w : Word := i::l
      have hl : 0<l.length := by simp [l]
      have hwt : w.length-1=(l.length-1)+1 := by simp [w];omega
      let f : Parts → ℝ := fun t => mon w t*smallHead h t
      have hf : Measurable f := (mon_meas _).mul (smallHead_meas _)
      have hfi : Integrable f (simplex ((l.length-1)+1) 1) := by
        have ht := (mon_test w).mul (smallHead_tests h w.length)
        have he : w.length = (l.length-1)+1+1 := by simp [w];omega
        rw [he] at ht
        exact ht.integrable le_rfl
      obtain ⟨hint,he⟩ := simplex_split zero_le_one le_rfl hf hfi
      let g : ℝ → ℝ := fun x => weight w * residual (l.length-1) 1 f x
      have hgi : IntervalIntegrable g volume 0 1 := hint.const_mul _
      have hg : ∀ᵐ x ∂volume.restrict (Ioc 0 1), g x=
          (if x≤h then weight w * term i x * term (grade l-1) (1-x) else 0) := by
        have ha : ∀ᵐ x ∂volume.restrict (Ioo 0 1), g x=
          (if x≤h then weight w * term i x * term (grade l-1) (1-x) else 0) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          unfold g residual f w
          by_cases hx' : x≤h
          · simp only [smallHead,firstVal,List.getD_cons_zero,hx',if_true,mon_cons,mul_one,
              MeasureTheory.integral_const_mul]
            rw [mon_integral_total l hl (sub_pos.mpr hx.2) (by linarith only [hx.1])]
            ring
          · simp [smallHead,firstVal,hx']
        rwa [MeasureTheory.restrict_Ioo_eq_restrict_Ioc] at ha
      have hgd : ∀ᵐ x ∂volume.restrict (Ioc 0 1), g x≤(grade w:ℝ) := by
        filter_upwards [hg,ae_restrict_mem measurableSet_Ioc] with x hx hx'
        rw [hx]
        split
        · have hb := binomial_density_bound (i:=i) (j:=grade l-1) (show x∈Icc 0 1 from ⟨hx'.1.le,hx'.2⟩)
          have hg0 : 1≤grade l := by unfold grade; omega
          have he : grade w-1=i+(grade l-1)+1 := by unfold grade w; simp; omega
          have he' : grade w=i+(grade l-1)+2 := by omega
          unfold weight
          rw [he]
          exact hb.trans (by exact_mod_cast (show i+(grade l-1)+1≤grade w by omega))
        · positivity
      have hgi₁ := hgi.mono_set (c:=0) (d:=h) (by
        rw [uIcc_of_le hh,uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hh'.le)
      have hgi₂ := hgi.mono_set (c:=h) (d:=1) (by
        rw [uIcc_of_le hh'.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hh le_rfl)
      have hpay : (∫ x in (0:ℝ)..h,g x) ≤ (grade w:ℝ)*h := by
        have ht := integral_mono_Ioc hh hgi₁ intervalIntegrable_const
          (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hh'.le) hgd)
        simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using ht
      have hzero : (∫ x in h..(1:ℝ),g x)=0 := by
        rw [intervalIntegral.integral_of_le hh'.le]
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hh le_rfl) hg,
          ae_restrict_mem measurableSet_Ioc] with x hx hx'
        rwa [if_neg (not_le.mpr hx'.1)] at hx
      change integralMom (smallHead h) w ≤ _
      unfold integralMom raw
      change weight w*(∫ t,f t ∂simplex (w.length-1) 1)≤_
      rw [hwt,he,← intervalIntegral.integral_const_mul]
      change (∫ x in (0:ℝ)..1,g x)≤_
      rw [← integral_add_adjacent_intervals hgi₁ hgi₂,hzero,add_zero]
      exact hpay
#print axioms normalized_smallHead
end EHReflect.Moments.K497
