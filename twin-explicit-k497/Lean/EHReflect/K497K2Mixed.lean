import EHReflect.K497K2Discrete
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Set Finset Grid Radius Leibniz
set_option maxHeartbeats 3000000

theorem mixed_energy_integral {F : ℝ→ℝ} (hF : HasTower F) {D : ℕ} (hD : 2≤D)
    {B C : ℝ} (hB : ∀ x,|Leibniz.D 2 F x|≤B) (hC : 0≤C)
    (hLip : ∀ x y,|Leibniz.D 2 F x-Leibniz.D 2 F y|≤C*|x-y|) :
    mixedEnergy D (sample D F)≤
      (∫ x in (0:ℝ)..1,∫ y in x..1,K2 (Leibniz.D 2 F) x y)+B*C/D := by
  let H := Leibniz.D 2 F
  let K := K2 H
  let L := fun x t : ℝ=>K x (x+t)
  let E := fun t : ℝ=>∫ x in (0:ℝ)..1-t,L x t
  have hBnn : 0≤B := (abs_nonneg _).trans (hB 0)
  have hK : Continuous (Function.uncurry K) := K2_cont (towerCont hF 2) hC hLip
  have hL : Continuous (Function.uncurry L) := hK.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd))
  obtain ⟨_,hInt,hTri⟩ := tri_down (by norm_num : (0:ℝ)≤1) (box_continuous hL)
  change IntervalIntegrable E volume 0 1 at hInt
  have htri : (∫ t in (0:ℝ)..1,E t)=∫ x in (0:ℝ)..1,∫ y in x..1,K x y := by
    have he (x : ℝ) : (∫ t in (0:ℝ)..1-x,L x t)=∫ y in x..1,K x y := by
      unfold L
      simp_rw [add_comm x]
      rw [intervalIntegral.integral_comp_add_right]
      simp
    simp_rw [he] at hTri
    exact hTri.symm
  have hnn (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0≤E t :=
    intervalIntegral.integral_nonneg (sub_nonneg.mpr ht.2) (fun _ _=>sq_nonneg _)
  have hpos : 0<D := by omega
  have hErr (i : ℕ) (hi : i+1<D) :
      (1/(D:ℝ))*E (cell D (i+1))≤
        (∫ t in cell D i..cell D (i+1),E t)+ (1/(D:ℝ))*(B*C/D) := by
    let a := cell D i
    let b := cell D (i+1)
    have ha := cell_bound hpos (show i≤D by omega)
    have hb := cell_bound hpos (show i+1≤D by omega)
    have hab : a≤b := cell_mono D (Nat.le_succ i)
    have hp (t : ℝ) (ht : t∈Icc a b) : E b≤E t+B*C/D := by
      have ht' : t∈Icc (0:ℝ) 1 := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      have hpt (x : ℝ) : L x b≤L x t+B*C/D := by
        have h := K2_shift_bound (towerCont hF 2) hC hLip hB x (x+b) (x+t)
        change |L x b-L x t|≤_ at h
        rw [show x+b-(x+t)=b-t by ring,abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
        have he : b-t≤1/(D:ℝ) := by
          have hwidth := cell_width D i
          change b-a=1/(D:ℝ) at hwidth
          linarith only [hwidth,ht.1]
        have hh := mul_le_mul_of_nonneg_left he (mul_nonneg hBnn hC)
        rw [show B*C*(1/(D:ℝ))=B*C/D by ring] at hh
        linarith only [(abs_le.mp h).2,hh]
      have hc (u : ℝ) : Continuous (fun x=>L x u) := hL.comp (continuous_id.prodMk continuous_const)
      have hh := intervalIntegral.integral_mono_on (μ:=volume) (sub_nonneg.mpr hb.2)
        ((hc b).intervalIntegrable 0 (1-b)) (((hc t).add continuous_const).intervalIntegrable 0 (1-b))
        (fun x _=>hpt x)
      rw [intervalIntegral.integral_add ((hc t).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hh
      have he : (∫ x in (0:ℝ)..1-b,L x t)≤E t := by
        exact intervalIntegral.integral_mono_interval le_rfl (sub_nonneg.mpr hb.2)
          (by linarith only [ht.2]) (Eventually.of_forall fun _=>sq_nonneg _) ((hc t).intervalIntegrable 0 (1-t))
      have hPay : (1-b)*(B*C/D)≤B*C/D := mul_le_of_le_one_left (by positivity) (by linarith only [hb.1])
      change E b≤_ at hh
      linarith only [hh,he,hPay]
    have hB : IntervalIntegrable E volume a b := sub_interval_integrable hInt ha.1 hab hb.2
    have h := intervalIntegral.integral_mono_on (μ:=volume) hab (intervalIntegral.intervalIntegrable_const (E b))
      (hB.add (intervalIntegral.intervalIntegrable_const (B*C/D))) (fun t ht=>hp t ht)
    rw [intervalIntegral.integral_const,intervalIntegral.integral_add hB (intervalIntegral.intervalIntegrable_const (B*C/D)),
      intervalIntegral.integral_const,smul_eq_mul] at h
    have hwidth := cell_width D i
    change b-a=1/(D:ℝ) at hwidth
    rw [hwidth] at h
    exact h
  have he : mixedEnergy D (sample D F)=
      ∑ i∈range (D-1),(1/((i:ℝ)+1)^2)*(∑ j∈range (D-(i+1)),((D:ℝ)*step (step (sample D F) (i+1)) 1 j)^2) := by
    unfold mixedEnergy
    rw [show D=(D-1)+1 by omega,sum_range_succ']
    simp
  rw [he]
  have hsum : (∑ i∈range (D-1),(1/((i:ℝ)+1)^2)*(∑ j∈range (D-(i+1)),((D:ℝ)*step (step (sample D F) (i+1)) 1 j)^2)) ≤
      ∑ i∈range (D-1),(1/(D:ℝ))*E (cell D (i+1)) := by
    apply sum_le_sum
    intro i hi
    have h := discrete_shift (i:=i+1) hF hpos (by omega : 0 < i+1) (by have := mem_range.mp hi;omega) hK
    simpa only [Nat.cast_succ,E,L,K,H,cell] using h
  refine hsum.trans ?_
  refine (sum_le_sum (fun i hi=>hErr i (by have := mem_range.mp hi;omega))).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have hs := grid_integral hInt hpos 0 (D-1) (by omega)
  simp only [zero_add,cell_zero] at hs
  rw [←hs]
  have hcell := cell_bound hpos (Nat.sub_le D 1)
  -- replace global nonnegative premise by direct interval integrals, since E outside [0,1] may negative.
  have hTail : 0≤∫ t in cell D (D-1)..1,E t := intervalIntegral.integral_nonneg hcell.2 fun t ht=>hnn t ⟨hcell.1.trans ht.1,ht.2⟩
  have hA := sub_interval_integrable hInt le_rfl hcell.1 hcell.2
  have hB' := sub_interval_integrable hInt hcell.1 hcell.2 le_rfl
  have hAdd := intervalIntegral.integral_add_adjacent_intervals hA hB'
  have hErr' : ((D-1:ℕ):ℝ)*(1/(D:ℝ)*(B*C/D))≤B*C/D := by
    rw [←mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    rw [mul_one_div,div_le_one (by positivity)]
    exact_mod_cast Nat.sub_le D 1
  rw [←htri]
  linarith only [hTail,hAdd,hErr']
#print axioms mixed_energy_integral
end EHReflect.Resolution.K497
