import EHReflect.RadiusRankReference
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate

theorem energy_step_small {F : ℝ→ℝ} (hb : Bend F 1664) (hg : Continuous (deriv F))
    {h : ℝ} (h0 : 0≤h) (h1 : h≤1) :
    EHReflect.energy (1-h) (stepDiff (deriv F) h) ≤ (1664*h)^2 := by
  have hc := stepDiff_continuous hg h
  have ht := interval_sq_bound hc (show (0:ℝ)≤1-h by linarith) (fun x hx => by
    have hx' : x∈Icc (0:ℝ) 1 := ⟨hx.1,by linarith only [hx.2,h0]⟩
    have hy : x+h∈Icc (0:ℝ) 1 := ⟨by linarith only [hx.1,h0],by linarith only [hx.2]⟩
    have hh := lipschitz hb.second.1 hb.second.2 hx' hy
    rw [show x+h-x=h by ring,abs_of_nonneg h0] at hh
    simpa [stepDiff,abs_sub_comm] using hh)
  exact ht.trans (by simp only [sub_zero];exact mul_le_of_le_one_left (sq_nonneg _) (by linarith))

theorem energy_step_large {g : ℝ→ℝ} (hg : Continuous g)
    {h : ℝ} (h0 : 0≤h) (h1 : h≤1) :
    EHReflect.energy (1-h) (stepDiff g h)≤4*EHReflect.energy 1 g := by
  have hgp := hg.comp (continuous_id.add continuous_const : Continuous (fun x : ℝ => x+h))
  have ht := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ)≤1-h by linarith)
    ((stepDiff_continuous hg h).pow 2 |>.intervalIntegrable _ _)
    (((continuous_const.mul (hg.pow 2)).add (continuous_const.mul (hgp.pow 2))).intervalIntegrable _ _)
    (fun x _ => by unfold stepDiff; nlinarith only [sq_nonneg (g x+g (x+h))] :
      ∀ x∈Icc (0:ℝ) (1-h), (stepDiff g h x)^2≤2*(g x)^2+2*(g (x+h))^2)
  have ha : (∫ x in (0:ℝ)..1-h,(g x)^2)≤EHReflect.energy 1 g :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (.of_forall fun _ => sq_nonneg _) ((hg.pow 2).intervalIntegrable _ _)
  have he : (∫ x in (0:ℝ)..1-h,(g (x+h))^2) = ∫ x in h..1,(g x)^2 := by
    simpa only [zero_add,sub_add_cancel] using
      intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=1-h) (fun x=> (g x)^2) h
  have hb : (∫ x in h..1,(g x)^2)≤EHReflect.energy 1 g :=
    intervalIntegral.integral_mono_interval h0 h1 le_rfl (.of_forall fun _=>sq_nonneg _)
      ((hg.pow 2).intervalIntegrable _ _)
  unfold EHReflect.energy at *
  rw [intervalIntegral.integral_add
    ((continuous_const.mul (hg.pow 2)).intervalIntegrable _ _)
    ((continuous_const.mul (hgp.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ht
  simp only [Function.comp_apply,id_eq] at ht
  rw [he] at ht
  linarith only [ht,ha,hb]

theorem weighted_ref_bound {F : ℝ→ℝ} (hf : Regular F) (hb : Bend F 1664)
    (hE : EHReflect.energy 1 (deriv F)≤3/4) {u : ℝ} (hu : 0<u) (m : ℕ) :
    rankedRef m u 1 F≤25 := by
  cases m with
  | zero => simp [rankedRef]
  | succ m =>
    obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hf.smooth
    have hg : Continuous (deriv F) := hc.continuous
    have hprof := hf.cost.profile
    have ha : natInt 0 u 1 (rankSq F)≤3/4 := by
      simpa [refSq] using (refSq_bound hu zero_lt_one le_rfl hprof
        (fun x => (hd x).hasDerivAt) hg 1).trans hE
    let l : ℝ := 1/2048
    let H := fun x => densityAtom u x * refSq m u (1-x) (stepDiff F x)
    have hHi : IntervalIntegrable H volume 0 1 := rankedRef_int hu hprof m
    have hL : 0<l := by norm_num [l]
    have hL' : l≤1 := by norm_num [l]
    have hH₁ : IntervalIntegrable H volume 0 l := hHi.mono_set (by
      rw [Set.uIcc_of_le hL.le,Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hL')
    have hH₂ : IntervalIntegrable H volume l 1 := hHi.mono_set (by
      rw [Set.uIcc_of_le hL',Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hL.le le_rfl)
    have hstep (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
        refSq m u (1-x) (stepDiff F x)≤EHReflect.energy (1-x) (stepDiff (deriv F) x) :=
      refSq_bound hu (sub_pos.mpr hx.2) (by linarith [hx.1]) (hprof.step hx.1.le)
        (stepDiff_deriv (fun x => (hd x).hasDerivAt) x) (stepDiff_continuous hg x) m
    have hsmall (x : ℝ) (hx : x∈Ioo (0:ℝ) l) : H x≤1664^2*x := by
      have hx' : x∈Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans_le hL'⟩
      unfold H densityAtom sieveGate
      split
      · have hh := (mul_le_mul_of_nonneg_left ((hstep x hx').trans (energy_step_small hb hg hx.1.le hx'.2.le)) (div_nonneg zero_le_one hx'.1.le))
        exact hh.trans_eq (by field_simp [hx.1.ne'];ring)
      · rw [zero_mul];exact mul_nonneg (by norm_num) hx'.1.le
    have hlarge (x : ℝ) (hx : x∈Ioo l 1) : H x≤3*x⁻¹ := by
      have hx' : x∈Ioo (0:ℝ) 1 := ⟨hL.trans hx.1,hx.2⟩
      unfold H densityAtom sieveGate
      split
      · have hE3 : 4*EHReflect.energy 1 (deriv F)≤3 := by linarith only [hE]
        have hh := (hstep x hx').trans ((energy_step_large hg hx'.1.le hx'.2.le).trans hE3)
        simpa [one_div,mul_comm] using mul_le_mul_of_nonneg_left hh (div_nonneg zero_le_one hx'.1.le)
      · rw [zero_mul];exact mul_nonneg (by norm_num) (inv_nonneg.mpr hx'.1.le)
    have hS := intervalIntegral.integral_mono_on_of_le_Ioo hL.le hH₁
      ((continuous_const.mul continuous_id).intervalIntegrable 0 l) hsmall
    have hi : IntervalIntegrable (fun x : ℝ => 3*x⁻¹) volume l 1 :=
      ((continuous_id.continuousOn.inv₀ (fun x hx => by
        rw [Set.uIcc_of_le hL'] at hx;exact (hL.trans_le hx.1).ne')).intervalIntegrable).const_mul 3
    have hB := intervalIntegral.integral_mono_on_of_le_Ioo hL' hH₂ hi hlarge
    rw [intervalIntegral.integral_const_mul] at hS
    simp only [id_eq] at hS
    rw [integral_id] at hS
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hL zero_lt_one] at hB
    have hlog : Real.log (1/l)≤77/10 := by
      rw [show 1/l=(2:ℝ)^11 by norm_num [l],Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [Real.log_two_lt_d9]
    rw [rankedRef_eq hu hprof m,← intervalIntegral.integral_add_adjacent_intervals hH₁ hH₂]
    change natInt 0 u 1 (rankSq F) + ((∫ x in (0:ℝ)..l,H x)+(∫ x in l..1,H x))≤25
    have hsmallnum : (1664:ℝ)^2*(l^2-0^2)/2≤1/2 := by norm_num [l]
    linarith only [ha,hS,hB,hlog,hsmallnum]

#print axioms energy_step_small
#print axioms energy_step_large
#print axioms weighted_ref_bound
end EHReflect.Resolution.Radius
