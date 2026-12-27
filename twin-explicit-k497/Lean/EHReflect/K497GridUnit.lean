import EHReflect.K497QuotientShort
import EHReflect.K497ResidualClosed
import EHReflect.RadiusTwoScaleUnit
noncomputable section
namespace EHReflect.Resolution.K497
open Leibniz Grid Set Finset MeasureTheory Radius Moments Weighted K497Integration.Rate
set_option maxHeartbeats 2000000

theorem diff_sq_integral {G H : ℝ→ℝ} (hd : ∀ x,HasDerivAt G (H x) x) (hH : Continuous H)
    {a b : ℝ} (hab : a<b) :
    (G b-G a)^2≤(b-a)*(∫ x in a..b,(H x)^2) := by
  have hm := mean_square (hH.comp (continuous_id.add continuous_const : Continuous (fun x : ℝ=>x+a))) (sub_pos.mpr hab)
  change ((∫ s in (0:ℝ)..b-a,H (s+a))/(b-a))^2≤(∫ s in (0:ℝ)..b-a,(H (s+a))^2)/(b-a) at hm
  rw [intervalIntegral.integral_comp_add_right (f:=H),intervalIntegral.integral_comp_add_right (f:=fun x=>H x^2),zero_add,sub_add_cancel] at hm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) (hH.intervalIntegrable _ _)] at hm
  rw [div_pow] at hm
  have h := (div_le_div_iff₀ (pow_pos (sub_pos.mpr hab) 2) (sub_pos.mpr hab)).mp hm
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hab)
  nlinarith only [h,(show (b-a)*(b-a)= (b-a)^2 by ring)]

theorem sampled_unit_energy {D : ℕ} (hd : 2≤D) {F : ℝ→ℝ} (hF : HasTower F) (r : ℕ) :
    (D:ℝ)^2*(∑ n∈ranks r,unitMass (n+1) D (sample D F))≤
      (∫ x in (0:ℝ)..1,(Leibniz.D 2 F x)^2)/D := by
  simp_rw [unit_mass_step (by omega : 1≤D)]
  have hs : (∑ n∈ranks r,mass n (D-1) (step (sample D F) 1))≤total r (D-1) (step (sample D F) 1) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>mass_nn _ _ _)
  have ht := (mul_le_mul_of_nonneg_left hs (sq_nonneg (D:ℝ))).trans
    (mul_le_mul_of_nonneg_left (total_bound (by omega : 0<D-1) r _) (sq_nonneg (D:ℝ)))
  refine ht.trans ?_
  rw [sqEnergy,mul_sum]
  let h : ℝ := 1/D
  let G := quotientStep F h
  have hh : 0<h := by unfold h;positivity
  have hDg (x : ℝ) : HasDerivAt G (quotientStep (deriv F) h x) x :=
    (stepDiff_deriv (hF 0) h x).div_const h
  have hGd : Continuous (quotientStep (deriv F) h) := (stepDiff_continuous (towerCont hF 1) h).div_const h
  have he (j : ℕ) : (D:ℝ)^2*(step (step (sample D F) 1) 1 j)^2 =
      (G ((j:ℝ)/D)-G (((j:ℝ)+1)/D))^2 := by
    unfold G h quotientStep stepDiff step sample
    push_cast
    rw [add_div (j:ℝ) 1,show ((j:ℝ)+1+1)/D=(j:ℝ)/D+1/D+1/D by ring]
    field_simp
    ring
  simp_rw [he]
  have hb : (∑ j∈range (D-1),(G ((j:ℝ)/D)-G (((j:ℝ)+1)/D))^2) ≤
      ∑ j∈range (D-1),h*(∫ x in ((j:ℝ)/D)..(((j:ℝ)+1)/D),(quotientStep (deriv F) h x)^2) := by
    apply sum_le_sum
    intro j hj
    have hlt : (j:ℝ)/D<((j:ℝ)+1)/D := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
    have h' := diff_sq_integral hDg hGd hlt
    rw [show ((j:ℝ)+1)/D-(j:ℝ)/D=h by unfold h;ring] at h'
    linarith only [h',show (G ((j:ℝ)/D)-G (((j:ℝ)+1)/D))^2=(G (((j:ℝ)+1)/D)-G ((j:ℝ)/D))^2 by ring]
  refine hb.trans ?_
  rw [←mul_sum]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=fun j:ℕ=>(j:ℝ)/D) (n:=D-1)
    (fun j _=>(hGd.pow 2).intervalIntegrable ((j:ℝ)/D) (((j+1:ℕ):ℝ)/D))
  simp only [Nat.cast_succ,Nat.cast_zero,zero_div] at hsum
  rw [hsum]
  have heq : ((D-1:ℕ):ℝ)/D=1-h := by
    rw [Nat.cast_sub (by omega : 1≤D),Nat.cast_one]
    unfold h
    field_simp
  rw [heq]
  have hgDer : deriv G = quotientStep (deriv F) h := funext fun x=>(hDg x).deriv
  rw [←hgDer]
  have hq := quotient_energy_short (hF 0) (hF 1) (towerCont hF 2) hh
    (w:=1-h) (by unfold h;rw [sub_nonneg];exact (div_le_one (by positivity)).mpr (by exact_mod_cast (show 1≤D by omega))) (by linarith)
  exact (mul_le_mul_of_nonneg_left hq hh.le).trans_eq (by unfold h;ring)
#print axioms sampled_unit_energy
end EHReflect.Resolution.K497
