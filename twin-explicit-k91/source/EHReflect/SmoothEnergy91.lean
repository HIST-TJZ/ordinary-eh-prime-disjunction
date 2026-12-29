import EHReflect.SmoothBound91
noncomputable section
namespace EHReflect.Arithmetic.Quartic91
open Set MeasureTheory Filter Topology
open scoped ContDiff Interval
open intervalIntegral

theorem eq_derivs {F G : ℝ→ℝ} {a b x : ℝ}
    (h : ∀ t∈Ioo a b,F t=G t) (hx : x∈Ioo a b) :
    deriv F x=deriv G x ∧ deriv (deriv F) x=deriv (deriv G) x := by
  have hh : F =ᶠ[𝓝 x] G := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact h y hy
  exact ⟨hh.deriv_eq,hh.deriv.deriv_eq⟩

theorem energy_eq_open {F G : ℝ→ℝ} {a b : ℝ} (hab : a≤b)
    (h : ∀ t∈Ioo a b,F t=G t) :
    (∫ t in a..b,(F t)^2)=(∫ t in a..b,(G t)^2) := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  apply MeasureTheory.integral_congr_ae
  have hh : ∀ᵐ x : ℝ ∂volume,x≠b := by rw [ae_iff];simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hh] with x hx hn
  rw [h x ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩]

theorem energy_subinterval {F : ℝ→ℝ} (hc : Continuous F) {a b c d : ℝ}
    (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    (∫ x in b..c,(F x)^2)≤∫ x in a..d,(F x)^2 :=
  intervalIntegral.integral_mono_interval hab hbc hcd (Eventually.of_forall fun _=>sq_nonneg _) ((hc.pow 2).intervalIntegrable _ _)

theorem energy_band {F : ℝ→ℝ} {a b B : ℝ} (hc : Continuous F) (hab : a≤b)
    (h : ∀ x∈Icc a b,|F x|≤B) :
    (∫ x in a..b,(F x)^2)≤(b-a)*B^2 := by
  calc
    _ ≤ ∫ x in a..b,B^2 := intervalIntegral.integral_mono_on hab ((hc.pow 2).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun x hx=>by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (h _ hx) _)
    _ = _ := by simp

theorem energy_sum_bound {F G0 G1 G2 : ℝ→ℝ} {e B : ℝ}
    (he : 0<e) (he' : e≤ell/3)
    (hc : Continuous F) (h0c : Continuous G0) (h1c : Continuous G1) (h2c : Continuous G2)
    (hbound : ∀ x∈Icc (0:ℝ) L,|F x|≤B)
    (h0 : ∀ x∈Ioo (0:ℝ) 1,F x=G0 x)
    (h1 : ∀ x∈Ioo (1+e) c,F x=G1 x)
    (h2 : ∀ x∈Ioo (c+e) (L-e),F x=G2 x) :
    (∫ x in (0:ℝ)..L,(F x)^2)≤
      (∫ x in (0:ℝ)..1,(G0 x)^2)+(∫ x in (1:ℝ)..c,(G1 x)^2)+(∫ x in c..L,(G2 x)^2)+3*e*B^2 := by
  have hr0 : 0≤(1:ℝ) := zero_le_one
  have hr1 : (1:ℝ)≤1+e := by linarith
  have hr2 : 1+e≤c := by unfold c a ell at *;linarith
  have hr3 : c≤c+e := by linarith
  have hr4 : c+e≤L-e := by unfold L;linarith
  have hr5 : L-e≤L := by linarith
  have ha := hc.pow 2
  have hx0 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 1) (ha.intervalIntegrable (μ:=volume) 1 (1+e))
  have hx1 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 (1+e)) (ha.intervalIntegrable (μ:=volume) (1+e) c)
  have hx2 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 c) (ha.intervalIntegrable (μ:=volume) c (c+e))
  have hx3 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 (c+e)) (ha.intervalIntegrable (μ:=volume) (c+e) (L-e))
  have hx4 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 (L-e)) (ha.intervalIntegrable (μ:=volume) (L-e) L)
  have hp0 := energy_eq_open hr0 h0
  have hp1 := energy_eq_open hr2 h1
  have hp2 := energy_eq_open hr4 h2
  have hq1 := (energy_eq_open hr2 h1).le.trans (energy_subinterval h1c hr1 hr2 le_rfl)
  have hq2 := (energy_eq_open hr4 h2).le.trans (energy_subinterval h2c hr3 hr4 hr5)
  have hb0 := energy_band hc hr1 (fun x hx=>hbound x ⟨hr0.trans hx.1,hx.2.trans (hr2.trans (hr3.trans (hr4.trans hr5)))⟩)
  have hb1 := energy_band hc hr3 (fun x hx=>hbound x ⟨(hr0.trans (hr1.trans hr2)).trans hx.1,hx.2.trans (hr4.trans hr5)⟩)
  have hb2 := energy_band hc hr5 (fun x hx=>hbound x ⟨(hr0.trans (hr1.trans (hr2.trans (hr3.trans hr4)))).trans hx.1,hx.2⟩)
  linarith only [hx0,hx1,hx2,hx3,hx4,hp0,hq1,hq2,hb0,hb1,hb2]

theorem smooth_energy_exists :
    ∃ e,0<e ∧ e≤ell ∧
    (∫ x in (0:ℝ)..L,(deriv (smooth e) x)^2)<246 ∧
    (∫ x in (0:ℝ)..L,(deriv (deriv (smooth e)) x)^2)<97300000 := by
  obtain ⟨B,hB,hbound⟩ := smooth_bounded
  let S1 := (∫ x in (0:ℝ)..1,(p0d x)^2)+(∫ x in (1:ℝ)..c,(p1d x)^2)+(∫ x in c..L,(p2d x)^2)
  let S2 := (∫ x in (0:ℝ)..1,(p0dd x)^2)+(∫ x in (1:ℝ)..c,(p1dd x)^2)+(∫ x in c..L,(p2dd x)^2)
  have h1 : S1<246 := raw_E1
  have h2 : S2<97300000 := raw_E2
  let e := min (ell/3) (min ((246-S1)/(6*(B^2+1))) ((97300000-S2)/(6*(B^2+1))))
  have he : 0<e := lt_min (by norm_num [ell]) (lt_min (div_pos (sub_pos.mpr h1) (by positivity)) (div_pos (sub_pos.mpr h2) (by positivity)))
  have hel : e≤ell/3 := min_le_left _ _
  have hel' : e≤ell := hel.trans (by norm_num [ell])
  have he1 : e≤1 := hel.trans (by norm_num [ell])
  have hb := hbound e he he1
  have hC := smooth_smooth e
  have hD := (contDiff_infty_iff_deriv.mp hC).2
  have hDD := (contDiff_infty_iff_deriv.mp hD).2
  have hp0 : ∀ x∈Ioo (0:ℝ) 1,deriv (smooth e) x=p0d x ∧ deriv (deriv (smooth e)) x=p0dd x := by
    intro x hx
    have hh := eq_derivs (F:=smooth e) (G:=P0) (fun t ht=>smooth_left he hel' ht.2.le) hx
    rwa [show deriv P0=p0d from funext (fun t=>(P0d t).deriv),(P0dd x).deriv] at hh
  have hp1 : ∀ x∈Ioo (1+e) c,deriv (smooth e) x=p1d x ∧ deriv (deriv (smooth e)) x=p1dd x := by
    intro x hx
    have hh := eq_derivs (F:=smooth e) (G:=P1) (fun t ht=>smooth_middle1 he hel' ht.1.le ht.2.le) hx
    rwa [show deriv P1=p1d from funext (fun t=>(P1d t).deriv),(P1dd x).deriv] at hh
  have hp2 : ∀ x∈Ioo (c+e) (L-e),deriv (smooth e) x=p2d x ∧ deriv (deriv (smooth e)) x=p2dd x := by
    intro x hx
    have hh := eq_derivs (F:=smooth e) (G:=P2) (fun t ht=>smooth_middle2 he hel' ht.1.le ht.2.le) hx
    rwa [show deriv P2=p2d from funext (fun t=>(P2d t).deriv),(P2dd x).deriv] at hh
  have hI1 := energy_sum_bound he hel hD.continuous
    (continuous_iff_continuousAt.mpr fun x=>(P0dd x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x=>(P1dd x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x=>(P2dd x).continuousAt)
    (fun x hx=>(hb x hx).1) (fun x hx=>(hp0 x hx).1) (fun x hx=>(hp1 x hx).1) (fun x hx=>(hp2 x hx).1)
  have hh0 : Continuous p0dd := continuous_const.mul (continuous_id.pow 2)
  have hh1 : Continuous p1dd := (continuous_const.mul (continuous_const.sub ((continuous_id.sub continuous_const).div_const _))).div_const _
  have hh2 : Continuous p2dd := (continuous_const.mul (continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).div_const _)))).div_const _
  have hI2 := energy_sum_bound he hel hDD.continuous hh0 hh1 hh2
    (fun x hx=>(hb x hx).2) (fun x hx=>(hp0 x hx).2) (fun x hx=>(hp1 x hx).2) (fun x hx=>(hp2 x hx).2)
  have heq1 : e≤(246-S1)/(6*(B^2+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have heq2 : e≤(97300000-S2)/(6*(B^2+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hn := mul_nonneg he.le (sq_nonneg B)
  have h₁ := (le_div_iff₀ (show 0<6*(B^2+1) by positivity)).mp heq1
  have h₂ := (le_div_iff₀ (show 0<6*(B^2+1) by positivity)).mp heq2
  exact ⟨e,he,hel',by change _≤S1+3*e*B^2 at hI1; nlinarith only [hI1,h₁,hn,h1],
    by change _≤S2+3*e*B^2 at hI2; nlinarith only [hI2,h₂,hn,h2]⟩

#print axioms smooth_energy_exists
end EHReflect.Arithmetic.Quartic91
