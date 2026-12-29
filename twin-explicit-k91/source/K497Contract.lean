import K497SuperSolution
set_option linter.unusedVariables false
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Filter Set Topology intervalIntegral
open Balanced

theorem low_high {f : Parts → ℝ} {C h : ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (he : Almost (fun t => h < firstVal t → |error f t| ≤ C)) :
    AlmostTwo (fun t => h < max (firstVal t) (secondVal t) →
      min (firstVal t) (secondVal t) ≤ h →
      |side (error f) t| ≤ 2*C*min (firstVal t) (secondVal t)) := by
  have hlocal := he.side_bound_local
  intro n
  filter_upwards [hlocal n,ae_bring (show 1 ≤ n+1 by omega) zero_le_one le_rfl (hlocal n),
    first_pair_good n] with t ht hr hg
  intro hmax _
  rcases le_total (secondVal t) (firstVal t) with h|h
  · rw [max_eq_left h] at hmax
    rw [min_eq_right h]
    exact ht hmax
  · obtain ⟨e₁,e₂,e₃⟩ := swapped hf hs hg.1 hg.2.1
    rw [max_eq_right h] at hmax
    rw [min_eq_left h,← e₃,← e₂]
    exact hr (by rwa [e₁])

theorem integral_mono_Ioc {f g : ℝ → ℝ} {x y : ℝ} (hxy : x≤y)
    (hf : IntervalIntegrable f volume x y) (hg : IntervalIntegrable g volume x y)
    (h : f≤ᵐ[volume.restrict (Ioc x y)] g) : (∫ t in x..y,f t)≤∫ t in x..y,g t := by
  rw [intervalIntegral.integral_of_le hxy,intervalIntegral.integral_of_le hxy]
  exact setIntegral_mono_ae_restrict hf.1 hg.1 h

theorem excess_integral {g F : ℝ → ℝ} {h y E : ℝ} (hh : 0≤h) (hy : h≤y)
    (hg : IntervalIntegrable g volume 0 y) (hF : IntervalIntegrable F volume 0 y)
    (h₁ : ∀ᵐ u ∂volume.restrict (Ioc 0 h), g u ≤ F u)
    (h₂ : ∀ᵐ u ∂volume.restrict (Ioc 0 y), g u ≤ F u + E) :
    (∫ u in (0:ℝ)..y, g u) ≤ (∫ u in (0:ℝ)..y, F u) + E*(y-h) := by
  have hG₁ := hg.mono_set (c:=0) (d:=h) (by
    rw [uIcc_of_le hh,uIcc_of_le (hh.trans hy)]; exact Icc_subset_Icc le_rfl hy)
  have hG₂ := hg.mono_set (c:=h) (d:=y) (by
    rw [uIcc_of_le hy,uIcc_of_le (hh.trans hy)]; exact Icc_subset_Icc hh le_rfl)
  have hF₁ := hF.mono_set (c:=0) (d:=h) (by
    rw [uIcc_of_le hh,uIcc_of_le (hh.trans hy)]; exact Icc_subset_Icc le_rfl hy)
  have hF₂ := hF.mono_set (c:=h) (d:=y) (by
    rw [uIcc_of_le hy,uIcc_of_le (hh.trans hy)]; exact Icc_subset_Icc hh le_rfl)
  have he₁ := integral_mono_Ioc hh hG₁ hF₁ h₁
  have he₂ := integral_mono_Ioc hy hG₂ (hF₂.add intervalIntegrable_const)
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hh le_rfl) h₂)
  rw [intervalIntegral.integral_add hF₂ intervalIntegrable_const] at he₂
  simp only [intervalIntegral.integral_const,smul_eq_mul] at he₂
  rw [← integral_add_adjacent_intervals hG₁ hG₂,← integral_add_adjacent_intervals hF₁ hF₂]
  linarith

def goodBound (f : Parts → ℝ) (C D h E : ℝ) (t : Parts) :=
  h < max (firstVal t) (secondVal t) →
  |side (error f) t| ≤ barrier C D h (min (firstVal t) (secondVal t)) + E

theorem step_oriented {f : Parts → ℝ} {C D h E : ℝ}
    (hf : AllTests f) (hs : SymmetricTest f) (hh : 0<h) (hh' : h≤1)
    (hC : 0≤C) (hD : 0≤D) (hCD : 2*D≤C*h) (hE : 0≤E)
    (hfirst : Almost (fun t => h < firstVal t → |error f t|≤C))
    (hsecond : Almost (fun t => h < firstVal t → |error (error f) t|≤D))
    (hcur : AlmostTwo (goodBound f C D h E)) :
    AlmostTwo (fun t => secondVal t ≤ firstVal t →
      goodBound f C D h ((1-h)*E) t) := by
  have hlow := low_high hf hs hfirst
  have hcross := local_cross hf hs hsecond
  intro n
  filter_upwards [first_pair_good n,hlow n,hcross n,hlow.after_ae n,hcur.after_ae n] with t hg hl hc ha hb
  intro hxy hmax
  let x := secondVal t
  let y := firstVal t
  have hy : h<y := by simpa [max_eq_left hxy,y] using hmax
  have hy1 : y≤1 := (hg.2.1.coord 0).2
  have hx : 0<x := hg.2.2.2
  have hy0 : 0<y := hg.2.2.1
  have hxy' : x≤y := hxy
  rw [min_eq_right hxy]
  change |side (error f) t| ≤ barrier C D h x + (1-h)*E
  by_cases hxlow : x≤h
  · have hbase := hl hmax (by simpa only [min_eq_right hxy] using hxlow)
    rw [min_eq_right hxy] at hbase
    rw [barrier_low hxlow]
    exact hbase.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hh') hE))
  have hxh : h<x := lt_of_not_ge hxlow
  let g : ℝ → ℝ := fun u => |side (error f) (after u t)|
  let F : ℝ → ℝ := fun u => barrier C D h (min u x)
  have hcont : Continuous F := (barrier_cont hh).comp (continuous_id.min continuous_const)
  have hi : IntervalIntegrable g volume 0 y := side_after_int hf.error_all hg.1 hg.2.1
  have h₁ : ∀ᵐ u ∂volume.restrict (Ioc 0 h), g u ≤ F u := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc le_rfl hy.le) ha,ae_restrict_mem measurableSet_Ioc] with u hu hm
    have hmax' : h < max (firstVal (after u t)) (secondVal (after u t)) := by
      rw [(after_simple u t).1,(after_simple u t).2]
      exact hxh.trans_le (le_max_right _ _)
    have hmin' : min (firstVal (after u t)) (secondVal (after u t)) ≤ h := by
      rw [(after_simple u t).1]
      exact (min_le_left _ _).trans hm.2
    have hpay := hu hmax' hmin'
    rw [(after_simple u t).1,(after_simple u t).2] at hpay
    change g u ≤ barrier C D h (min u x)
    rw [barrier_low ((min_le_left _ _).trans hm.2)]
    exact hpay
  have h₂ : ∀ᵐ u ∂volume.restrict (Ioc 0 y), g u ≤ F u+E := by
    filter_upwards [hb] with u hu
    have hmax' : h < max (firstVal (after u t)) (secondVal (after u t)) := by
      rw [(after_simple u t).1,(after_simple u t).2]
      exact hxh.trans_le (le_max_right _ _)
    have hpay := hu hmax'
    rw [(after_simple u t).1,(after_simple u t).2] at hpay
    exact hpay
  have hint := excess_integral hh.le hy.le hi (hcont.intervalIntegrable _ _) h₁ h₂
  have hrec := side_recurrence hy0.le (hc hy)
  have hbar := barrier_min_deficit hh hxh.le hxy' hCD
  change y*|side (error f) t| ≤ 2*D*x + ∫ u in (0:ℝ)..y,g u at hrec
  change 2*D*x + ∫ u in (0:ℝ)..y,F u ≤ y*barrier C D h x at hbar
  have hex := mul_nonneg hh.le (mul_nonneg hE (sub_nonneg.mpr hy1))
  apply le_of_mul_le_mul_left _ hy0
  calc
    y*|side (error f) t| ≤ 2*D*x + ∫ u in (0:ℝ)..y,g u := hrec
    _ ≤ 2*D*x + (∫ u in (0:ℝ)..y,F u) + E*(y-h) := by linarith
    _ ≤ y*barrier C D h x + E*(y-h) := by linarith
    _ ≤ y*(barrier C D h x+(1-h)*E) := by nlinarith only [hex]

theorem step {f : Parts → ℝ} {C D h E : ℝ}
    (hf : AllTests f) (hs : SymmetricTest f) (hh : 0<h) (hh' : h≤1)
    (hC : 0≤C) (hD : 0≤D) (hCD : 2*D≤C*h) (hE : 0≤E)
    (hfirst : Almost (fun t => h < firstVal t → |error f t|≤C))
    (hsecond : Almost (fun t => h < firstVal t → |error (error f) t|≤D))
    (hcur : AlmostTwo (goodBound f C D h E)) :
    AlmostTwo (goodBound f C D h ((1-h)*E)) := by
  have ht := step_oriented hf hs hh hh' hC hD hCD hE hfirst hsecond hcur
  intro n
  filter_upwards [ht n,ae_bring (show 1 ≤ n+1 by omega) zero_le_one le_rfl (ht n),
    first_pair_good n] with t ha hb hg
  rcases le_total (secondVal t) (firstVal t) with h|h
  · exact ha h
  obtain ⟨e₁,e₂,e₃⟩ := swapped hf hs hg.1 hg.2.1
  intro hx
  have he := hb (by rwa [e₂,e₁])
  unfold goodBound at he
  rw [e₁,e₂,e₃,max_comm,min_comm] at he
  exact he hx

theorem barrier_bound {f : Parts → ℝ} {C D h G : ℝ}
    (hf : AllTests f) (hs : SymmetricTest f) (hh : 0<h) (hh' : h≤1)
    (hC : 0≤C) (hD : 0≤D) (hCD : 2*D≤C*h) (hG : 0≤G)
    (hfirst : Almost (fun t => h < firstVal t → |error f t|≤C))
    (hsecond : Almost (fun t => h < firstVal t → |error (error f) t|≤D))
    (hglobal : Almost (fun t => |error f t|≤G)) :
    AlmostTwo (goodBound f C D h 0) := by
  have hseq (j : ℕ) : AlmostTwo (goodBound f C D h (2*G*(1-h)^j)) := by
    induction j with
    | zero =>
      intro n
      filter_upwards [side_start hf hs hglobal n,first_pair_good n] with t ht hg
      intro _
      have hmin : 0≤min (firstVal t) (secondVal t) := le_min hg.2.2.1.le hg.2.2.2.le
      have hr := barrier_nn hC hD hh hmin
      rw [pow_zero,mul_one]
      exact ht.trans ((mul_le_of_le_one_right (by positivity) (hg.2.1.coord 0).2).trans
        (le_add_of_nonneg_left hr))
    | succ j ih =>
      rw [pow_succ,← mul_assoc,mul_comm (2*G*(1-h)^j)]
      exact step hf hs hh hh' hC hD hCD (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hh') _)) hfirst hsecond ih
  have hT : Tendsto (fun j : ℕ => 2*G*(1-h)^j) atTop (𝓝 0) := by
    have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hh') (by linarith : 1-h<1)
    simpa using hq.const_mul (2*G)
  intro n
  have ha := ae_all_iff.mpr (fun j => hseq j n)
  filter_upwards [ha] with t ht
  intro hg
  have hT' := hT.const_add (barrier C D h (min (firstVal t) (secondVal t)))
  simpa only [add_zero,goodBound] using (ge_of_tendsto hT' (Eventually.of_forall fun j => ht j hg))
#print axioms barrier_bound
end EHReflect.Moments.K497
