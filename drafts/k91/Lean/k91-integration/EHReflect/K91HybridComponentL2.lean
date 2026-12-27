import EHReflect.K91HybridIntegrable
noncomputable section
namespace EHReflect.Resolution.K91
open Set MeasureTheory Finset
open EHReflect.Arithmetic.Hybrid91
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem comp_mid_square {lam : ℕ} (hl : lam=20∨lam=40) {j : ℕ} (hj : j≤3) {x : ℝ}
    (hx : x∈Ioc left right) :
    (rawComp lam j x)^2=polyEval (polyMul (polyH lam j) (polyH lam j)) (q x)*
      Real.exp (-(2*(lam:ℝ))*x) := by
  rw [rawComp_middle hl hj hx,poly_square hl hj,mul_pow,neg_sq,←Real.exp_nat_mul]
  congr 1
  ring

theorem mid_change (F : ℝ→ℝ) :
    (∫ x in left..right,F (q x))=span*(∫ u in (0:ℝ)..1,F u) := by
  have he : (fun x:ℝ=>F (q x))=fun x=>F ((1/span)*x+(-left/span)) := by funext x;unfold q;congr 1;ring
  rw [he,intervalIntegral.integral_comp_mul_add F (one_div_ne_zero span_pos.ne')]
  have h0 : (1/span)*left+(-left/span)=0 := by ring
  have h1 : (1/span)*right+(-left/span)=1 := by
    calc
      _ = (right-left)/span := by ring
      _ = 1 := div_self span_pos.ne'
  rw [h0,h1,one_div,inv_inv,smul_eq_mul]

theorem comp_mid_integral {lam : ℕ} (hl : lam=20∨lam=40) {j : ℕ} (hj : j≤3) :
    (∫ x in Ioc left right,(rawComp lam j x)^2) =
    Real.exp (-2*(lam:ℝ)*left)*span*
      (∫ u in (0:ℝ)..1,polyEval (polyMul (polyH lam j) (polyH lam j)) u*
        Real.exp (-(2*(lam:ℝ)*span)*u)) := by
  let P := polyMul (polyH lam j) (polyH lam j)
  let F := fun u:ℝ=>polyEval P u*Real.exp (-(2*(lam:ℝ)*span)*u)
  have he : ∫ x in Ioc left right,(rawComp lam j x)^2 =
      ∫ x in Ioc left right,Real.exp (-2*(lam:ℝ)*left)*F (q x) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change (rawComp lam j x)^2=Real.exp (-2*(lam:ℝ)*left)*F (q x)
    rw [comp_mid_square hl hj hx]
    unfold F P
    rw [←mul_assoc,mul_comm (Real.exp (-2*(lam:ℝ)*left)),mul_assoc,←Real.exp_add]
    congr 1
    unfold q
    field_simp [span_pos.ne']
    ring
  rw [he]
  have hab : left≤right := by norm_num [left,right]
  rw [←intervalIntegral.integral_of_le hab,intervalIntegral.integral_const_mul,mid_change]
  unfold F P
  ring

theorem comp_full_integral {lam : ℕ} (hl : lam=20∨lam=40) {j : ℕ} (hj : j≤3) :
    (∫ x:ℝ,(rawComp lam j x)^2) =
      Real.exp (-2*(lam:ℝ)*left)*span*
        (∫ u in (0:ℝ)..1,polyEval (polyMul (polyH lam j) (polyH lam j)) u*
          Real.exp (-(2*(lam:ℝ)*span)*u))+
      (lam:ℝ)^(2*j)*Real.exp (-(2*(lam:ℝ))*right)/(2*(lam:ℝ)) := by
  have hI := (rawComp_int hl hj).2
  rw [(integral_three hI.integrableOn hI.integrableOn hI.integrableOn).2]
  have h0 : (∫ x in Iic left,(rawComp lam j x)^2)=0 := by
    rw [setIntegral_congr_fun measurableSet_Iic (g:=fun _=>0) (fun x hx=>by simp [rawComp_left lam hj hx])]
    simp
  have h2 : (∫ x in Ioi right,(rawComp lam j x)^2)=
      (lam:ℝ)^(2*j)*Real.exp (-(2*(lam:ℝ))*right)/(2*(lam:ℝ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx=>rawComp_right lam hj hx),
      integral_const_mul,integral_exp_mul_Ioi (a:=-(2*(lam:ℝ))) (by rcases hl with rfl|rfl <;> norm_num)]
    ring
  rw [h0,zero_add,comp_mid_integral hl hj,h2]

theorem comp_energy_upper {lam : ℕ} (hl : lam=20∨lam=40) {j : ℕ} (hj : j≤3) :
    (∫ x:ℝ,(rawComp lam j x)^2)≤(Hcomponent2 lam j:ℝ) := by
  rw [comp_full_integral hl hj,left_eq,right_eq,span_eq]
  let p := polyH lam j
  let P := polyMul p p
  let Q : ℚ := 2*(lam:ℚ)*taperLen
  have hQ : 0<Q := by rcases hl with rfl|rfl <;> norm_num [Q,taperLen,taperA,taperB]
  have hQ' : Q≤101 := by rcases hl with rfl|rfl <;> norm_num [Q,taperLen,taperA,taperB]
  have he := exp_poly_upper2 P hQ hQ'
  have he' : (Q:ℝ)=2*(lam:ℝ)*(taperLen:ℝ) := by unfold Q;push_cast;rfl
  rw [he'] at he
  have hI : 0≤(∫ u in (0:ℝ)..1,polyEval P u*Real.exp (-(2*(lam:ℝ)*(taperLen:ℝ))*u)) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    unfold P p
    rw [poly_square hl hj]
    positivity
  have hI' : 0≤(epUpper2 P Q:ℝ) := hI.trans he
  have hA : (Real.exp (-(2*(lam:ℝ))*(taperA:ℝ)))≤(enegHi (2*(lam:ℚ)*taperA):ℝ) := by
    have h := (eneg_bounds2 (x:=2*(lam:ℚ)*taperA) (by rcases hl with rfl|rfl <;> norm_num [taperA])
      (by rcases hl with rfl|rfl <;> norm_num [taperA])).2
    push_cast at h
    simpa only [neg_mul] using h
  have hB : (Real.exp (-(2*(lam:ℝ))*(taperB:ℝ)))≤(enegHi (2*(lam:ℚ)*taperB):ℝ) := by
    have h := (eneg_bounds2 (x:=2*(lam:ℚ)*taperB) (by rcases hl with rfl|rfl <;> norm_num [taperB])
      (by rcases hl with rfl|rfl <;> norm_num [taperB])).2
    push_cast at h
    simpa only [neg_mul] using h
  unfold Hcomponent2
  push_cast
  change _ ≤(enegHi (2*(lam:ℚ)*taperA):ℝ)*(taperLen:ℝ)*(epUpper2 P Q:ℝ)+
      (lam:ℝ)^(2*j)*(enegHi (2*(lam:ℚ)*taperB):ℝ)/(2*(lam:ℝ))
  have hL : 0≤(taperLen:ℝ) := by norm_num [taperLen,taperA,taperB]
  have heA : Real.exp (-2*(lam:ℝ)*(taperA:ℝ))≤(enegHi (2*(lam:ℚ)*taperA):ℝ) := by simpa only [neg_mul] using hA
  have hEa : 0≤(enegHi (2*(lam:ℚ)*taperA):ℝ) := (Real.exp_pos _).le.trans hA
  refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right heA hL) he hI (mul_nonneg hEa hL)) ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (by positivity)

theorem rawComp_L2_20 (j : ℕ) (hj : j≤3) :
    (∫ x:ℝ,(rawComp 20 j x)^2)≤ (if j=0 then 259/10^20 else if j=1 then 768/10^18 else if j=2 then 9777/10^16 else 461/10^11) := by
  have h := comp_energy_upper (lam:=20) (Or.inl rfl) hj
  interval_cases j
  · have hh := (Rat.cast_le (K:=ℝ)).mpr H20_0_2
    norm_num at hh ⊢
    exact h.trans hh
  · have hh := (Rat.cast_le (K:=ℝ)).mpr H20_1_2
    norm_num at hh ⊢
    exact h.trans hh
  · have hh := (Rat.cast_le (K:=ℝ)).mpr H20_2_2
    norm_num at hh ⊢
    exact h.trans hh
  · have hh := (Rat.cast_le (K:=ℝ)).mpr H20_3_2
    norm_num at hh ⊢
    exact h.trans hh

theorem rawComp_L2_40 (j : ℕ) (hj : j≤3) :
    (∫ x:ℝ,(rawComp 40 j x)^2)≤ (if j=0 then 304/10^36 else if j=1 then 1884/10^34 else if j=2 then 5254/10^31 else 6626/10^27) := by
  have h := comp_energy_upper (lam:=40) (Or.inr rfl) hj
  interval_cases j
  · have hh := (Rat.cast_le (K:=ℝ)).mpr H40_0_2
    norm_num at hh ⊢
    exact h.trans hh
  · have hh := (Rat.cast_le (K:=ℝ)).mpr H40_1_2
    norm_num at hh ⊢
    exact h.trans hh
  · have hh := (Rat.cast_le (K:=ℝ)).mpr H40_2_2
    norm_num at hh ⊢
    exact h.trans hh
  · have hh := (Rat.cast_le (K:=ℝ)).mpr H40_3_2
    norm_num at hh ⊢
    exact h.trans hh
#print axioms rawComp_L2_20
#print axioms rawComp_L2_40
end EHReflect.Resolution.K91
