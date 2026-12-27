import EHReflect.RadiusD53Profile
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace EHReflect.Resolution.Radius
open Finset Moments Grid Four Mirror Set Weighted
theorem right_pair_bound53 (i : ℕ) {C : ℝ}
    (h : ∀ j, j+i<fastD53 → |(fastD53:ℝ)*step (step (sample fastD53 (approximant 0)) i) 1 j|≤C) :
    (∑ j ∈ range (fastD53-i), ((fastD53:ℝ)*step (step (sample fastD53 (approximant 0)) i) 1 j)^2) ≤
      ((fastD53/16+i+2:ℕ):ℝ)*C^2 := by
  have hs : activeBand fastD53 i rightA53 rightB53 ⊆ range (fastD53-i) := filter_subset _ _
  refine (activeSum _ _ hs (right_support53 i) (fun j hj => h j (by have := mem_range.mp (hs hj);omega))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (show (activeBand fastD53 i rightA53 rightB53).card ≤ fastD53/16+i+2 from
    (activeBand_card fastD53 i rightA53 rightB53 (by decide)).trans
      (by rw [show rightB53-rightA53=fastD53/16 by decide]))

theorem left_pair_bound53 (i : ℕ) {C : ℝ}
    (h : ∀ j, j+i<fastD53 → |(fastD53:ℝ)*step (step (sample fastD53 (sym 2)) i) 1 j|≤C) :
    (∑ j ∈ range (fastD53-i), ((fastD53:ℝ)*step (step (sample fastD53 (sym 2)) i) 1 j)^2) ≤
      ((fastD53/32+2*i+4:ℕ):ℝ)*C^2 := by
  have hs : activeBand fastD53 i leftA53 leftB53 ∪ activeBand fastD53 i leftC53 leftE53 ⊆
      range (fastD53-i) := union_subset (filter_subset _ _) (filter_subset _ _)
  refine (activeSum _ _ hs (left_support53 i) (fun j hj => h j (by have := mem_range.mp (hs hj);omega))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (show (activeBand fastD53 i leftA53 leftB53 ∪ activeBand fastD53 i leftC53 leftE53).card ≤
      fastD53/32+2*i+4 from
    (activeTwo_card fastD53 i leftA53 leftB53 leftC53 leftE53 (by decide) (by decide)).trans
      (by rw [show leftB53-leftA53+(leftE53-leftC53)=fastD53/32 by decide]))

theorem right_short53 (i j : ℕ) (hj : j+i<fastD53) :
    |(fastD53:ℝ)*step (step (sample fastD53 (approximant 0)) i) 1 j|≤832*(i/fastD53) := by
  rw [change_step]
  have h := (approx_bend 0).gap (by decide : 0<fastD53) hj
  norm_num [width,dy] at h
  exact h

theorem left_short53 (i j : ℕ) (hj : j+i<fastD53) :
    |(fastD53:ℝ)*step (step (sample fastD53 (sym 2)) i) 1 j|≤1664*(i/fastD53) := by
  rw [change_step]
  have h := (sym_bend_small 2).gap (by decide : 0<fastD53) hj
  norm_num [width,dy] at h
  exact h

theorem right_long53 (i j : ℕ) (hj : j+i<fastD53) :
    |(fastD53:ℝ)*step (step (sample fastD53 (approximant 0)) i) 1 j|≤7/2 := by
  have h := sampled_pair_range (D:=fastD53) (i:=i) (j:=j) (by decide)
    (approx_bend 0).first (lo:=-7/2) (hi:=0) (fun x _ => approx_range 0 x)
  norm_num at h
  exact h

theorem left_long53 (i j : ℕ) (hj : j+i<fastD53) :
    |(fastD53:ℝ)*step (step (sample fastD53 (sym 2)) i) 1 j|≤7/2 := by
  have h := sampled_pair_range (D:=fastD53) (i:=i) (j:=j) (by decide)
    (sym_bend_small 2).first (lo:=-9/4) (hi:=5/4) (fun x _ => sym_range 2 x)
  norm_num at h
  exact h

theorem left_mid53 (i j : ℕ) (hi : i<fastD53/128) (hj : j+i<fastD53) :
    |(fastD53:ℝ)*step (step (sample fastD53 (sym 2)) i) 1 j|≤7/4 := by
  by_cases hC : j+i+1≤leftC53
  · have h := sampled_pair_range (D:=fastD53) (i:=i) (j:=j) (by decide)
      (sym_bend_small 2).first (lo:=-9/4) (hi:=-1/2) (fun x hx => by
        apply sym_range_left
        have he : x≤(leftC53:ℝ)/fastD53 := hx.2.trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hC) (by positivity))
        rw [show (leftC53:ℝ)/fastD53=1/2+width 2/2 by norm_num [leftC53,fastD53,width,dy]] at he
        exact he)
    norm_num at h
    exact h
  · have hB : leftB53≤j := by
      norm_num [fastD53,leftB53,leftC53] at *
      omega
    have h := sampled_pair_range (D:=fastD53) (i:=i) (j:=j) (by decide)
      (sym_bend_small 2).first (lo:=-1/2) (hi:=5/4) (fun x hx => by
        apply sym_range_right
        have he : (leftB53:ℝ)/fastD53≤x :=
          (div_le_div_of_nonneg_right (by exact_mod_cast hB) (by positivity)).trans hx.1
        rw [show (leftB53:ℝ)/fastD53=1/2-width 2/2 by norm_num [leftB53,fastD53,width,dy]] at he
        exact he)
    norm_num at h
    exact h

theorem right_sample_energy53 : mixedEnergy fastD53 (sample fastD53 (approximant 0)) < 450 := by
  let K : ℕ := fastD53/256
  have hk : K≤fastD53 := by decide
  unfold mixedEnergy
  rw [← sum_range_add_sum_Ico _ hk]
  have hshort : (∑ i ∈ range K, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD53-i), ((fastD53:ℝ)*step (step (sample fastD53 (approximant 0)) i) 1 j)^2))
      ≤ (832/(fastD53:ℝ))^2*((K:ℝ)*((fastD53/16+2:ℕ):ℝ)+(K:ℝ)^2/2) := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (right_pair_bound53 i (right_short53 i)) (by positivity)).trans ?_
    simpa only [one_mul,mul_one,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.mul_one,mul_assoc,show (2:ℕ)*1=2 by decide] using support_short_sum fastD53 K (fastD53/16) 1 832 (by decide)
  have hh : (∑ i ∈ Ico K fastD53, 1/(i:ℝ)) ≤ 8*(319/420:ℝ) := by
    have h := harmonic_dyadic (2^43) 8 (by decide)
    rw [show 4*(2^43)=K by decide, show K*2^8=fastD53 by decide] at h
    exact h
  have hlong : (∑ i ∈ Ico K fastD53, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD53-i), ((fastD53:ℝ)*step (step (sample fastD53 (approximant 0)) i) 1 j)^2))
      ≤ (7/2:ℝ)^2*((fastD53/16+2:ℕ)*(101/100:ℝ)/K+8*(319/420:ℝ)) := by
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (right_pair_bound53 i (right_long53 i)) (by positivity)).trans ?_
    simpa only [one_mul,mul_one,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.mul_one,mul_assoc,show (2:ℕ)*1=2 by decide] using support_long_sum fastD53 K (fastD53/16) 1 (7/2) (by decide) hk _ hh
  refine (add_le_add hshort hlong).trans_lt ?_
  norm_num [fastD53,K]

theorem left_sample_energy53 : mixedEnergy fastD53 (sample fastD53 (sym 2)) < 400 := by
  let K : ℕ := fastD53/1024
  let H : ℕ := fastD53/128
  have hk : K≤H := by decide
  have hhD : H≤fastD53 := by decide
  unfold mixedEnergy
  rw [← sum_range_add_sum_Ico _ hhD,← sum_range_add_sum_Ico _ hk]
  have hshort : (∑ i ∈ range K, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD53-i), ((fastD53:ℝ)*step (step (sample fastD53 (sym 2)) i) 1 j)^2))
      ≤ (1664/(fastD53:ℝ))^2*((K:ℝ)*((fastD53/32+4:ℕ):ℝ)+2*(K:ℝ)^2/2) := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (left_pair_bound53 i (left_short53 i)) (by positivity)).trans ?_
    simpa only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_assoc,show (2:ℕ)*2=4 by decide,show (2:ℝ)*2=4 by norm_num] using support_short_sum fastD53 K (fastD53/32) 2 1664 (by decide)
  have hh : (∑ i ∈ Ico K H,1/(i:ℝ)) ≤ 3*(319/420:ℝ) := by
    have h := harmonic_dyadic (2^41) 3 (by decide)
    rw [show 4*(2^41)=K by decide,show K*2^3=H by decide] at h
    exact h
  have hmid : (∑ i ∈ Ico K H, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD53-i), ((fastD53:ℝ)*step (step (sample fastD53 (sym 2)) i) 1 j)^2))
      ≤ (7/4:ℝ)^2*((fastD53/32+4:ℕ)*(101/100:ℝ)/K+2*(3*(319/420:ℝ))) := by
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (left_pair_bound53 i (fun j hj => left_mid53 i j (mem_Ico.mp hi).2 hj)) (by positivity)).trans ?_
    simpa only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_assoc,show (2:ℕ)*2=4 by decide,show (2:ℝ)*2=4 by norm_num] using support_long_sum H K (fastD53/32) 2 (7/4) (by decide) hk _ hh
  have hh' : (∑ i ∈ Ico H fastD53,1/(i:ℝ)) ≤ 7*(319/420:ℝ) := by
    have h := harmonic_dyadic (2^44) 7 (by decide)
    rw [show 4*(2^44)=H by decide,show H*2^7=fastD53 by decide] at h
    exact h
  have hfar : (∑ i ∈ Ico H fastD53, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD53-i), ((fastD53:ℝ)*step (step (sample fastD53 (sym 2)) i) 1 j)^2))
      ≤ (7/2:ℝ)^2*((fastD53/32+4:ℕ)*(101/100:ℝ)/H+2*(7*(319/420:ℝ))) := by
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (left_pair_bound53 i (left_long53 i)) (by positivity)).trans ?_
    simpa only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_assoc,show (2:ℕ)*2=4 by decide,show (2:ℝ)*2=4 by norm_num] using support_long_sum fastD53 H (fastD53/32) 2 (7/2) (by decide) hhD _ hh'
  refine (add_le_add (add_le_add hshort hmid) hfar).trans_lt ?_
  norm_num [fastD53,K,H]

#print axioms left_sample_energy53
#print axioms right_sample_energy53
end EHReflect.Resolution.Radius
