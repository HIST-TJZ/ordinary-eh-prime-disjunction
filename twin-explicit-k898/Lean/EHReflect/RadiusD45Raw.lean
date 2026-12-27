import EHReflect.RadiusSharpBend
import EHReflect.RadiusD45Profile
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace EHReflect.Resolution.Radius
open Finset Moments Grid Four Mirror Set Weighted
theorem right_pair_bound45 (i : ℕ) {C : ℝ}
    (h : ∀ j, j+i<fastD45 → |(fastD45:ℝ)*step (step (sample fastD45 (approximant 0)) i) 1 j|≤C) :
    (∑ j ∈ range (fastD45-i), ((fastD45:ℝ)*step (step (sample fastD45 (approximant 0)) i) 1 j)^2) ≤
      ((fastD45/16+i+2:ℕ):ℝ)*C^2 := by
  have hs : activeBand fastD45 i rightA45 rightB45 ⊆ range (fastD45-i) := filter_subset _ _
  refine (activeSum _ _ hs (right_support45 i) (fun j hj => h j (by have := mem_range.mp (hs hj);omega))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (show (activeBand fastD45 i rightA45 rightB45).card ≤ fastD45/16+i+2 from
    (activeBand_card fastD45 i rightA45 rightB45 (by decide)).trans
      (by rw [show rightB45-rightA45=fastD45/16 by decide]))

theorem left_pair_bound45 (i : ℕ) {C : ℝ}
    (h : ∀ j, j+i<fastD45 → |(fastD45:ℝ)*step (step (sample fastD45 (sym 2)) i) 1 j|≤C) :
    (∑ j ∈ range (fastD45-i), ((fastD45:ℝ)*step (step (sample fastD45 (sym 2)) i) 1 j)^2) ≤
      ((fastD45/32+2*i+4:ℕ):ℝ)*C^2 := by
  have hs : activeBand fastD45 i leftA45 leftB45 ∪ activeBand fastD45 i leftC45 leftE45 ⊆
      range (fastD45-i) := union_subset (filter_subset _ _) (filter_subset _ _)
  refine (activeSum _ _ hs (left_support45 i) (fun j hj => h j (by have := mem_range.mp (hs hj);omega))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (show (activeBand fastD45 i leftA45 leftB45 ∪ activeBand fastD45 i leftC45 leftE45).card ≤
      fastD45/32+2*i+4 from
    (activeTwo_card fastD45 i leftA45 leftB45 leftC45 leftE45 (by decide) (by decide)).trans
      (by rw [show leftB45-leftA45+(leftE45-leftC45)=fastD45/32 by decide]))

theorem right_short45 (i j : ℕ) (hj : j+i<fastD45) :
    |(fastD45:ℝ)*step (step (sample fastD45 (approximant 0)) i) 1 j|≤416*(i/fastD45) := by
  rw [change_step]
  have h := (approx_bend26 0).gap (by decide : 0<fastD45) hj
  norm_num [width,dy] at h
  exact h

theorem left_short45 (i j : ℕ) (hj : j+i<fastD45) :
    |(fastD45:ℝ)*step (step (sample fastD45 (sym 2)) i) 1 j|≤832*(i/fastD45) := by
  rw [change_step]
  have h := (sym_bend13 2).gap (by decide : 0<fastD45) hj
  norm_num [width,dy] at h
  exact h

theorem right_long45 (i j : ℕ) (hj : j+i<fastD45) :
    |(fastD45:ℝ)*step (step (sample fastD45 (approximant 0)) i) 1 j|≤7/2 := by
  have h := sampled_pair_range (D:=fastD45) (i:=i) (j:=j) (by decide)
    (approx_bend 0).first (lo:=-7/2) (hi:=0) (fun x _ => approx_range 0 x)
  norm_num at h
  exact h

theorem left_long45 (i j : ℕ) (hj : j+i<fastD45) :
    |(fastD45:ℝ)*step (step (sample fastD45 (sym 2)) i) 1 j|≤7/2 := by
  have h := sampled_pair_range (D:=fastD45) (i:=i) (j:=j) (by decide)
    (sym_bend_small 2).first (lo:=-9/4) (hi:=5/4) (fun x _ => sym_range 2 x)
  norm_num at h
  exact h

theorem left_mid45 (i j : ℕ) (hi : i<fastD45/128) (hj : j+i<fastD45) :
    |(fastD45:ℝ)*step (step (sample fastD45 (sym 2)) i) 1 j|≤7/4 := by
  by_cases hC : j+i+1≤leftC45
  · have h := sampled_pair_range (D:=fastD45) (i:=i) (j:=j) (by decide)
      (sym_bend_small 2).first (lo:=-9/4) (hi:=-1/2) (fun x hx => by
        apply sym_range_left
        have he : x≤(leftC45:ℝ)/fastD45 := hx.2.trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hC) (by positivity))
        rw [show (leftC45:ℝ)/fastD45=1/2+width 2/2 by norm_num [leftC45,fastD45,width,dy]] at he
        exact he)
    norm_num at h
    exact h
  · have hB : leftB45≤j := by
      norm_num [fastD45,leftB45,leftC45] at *
      omega
    have h := sampled_pair_range (D:=fastD45) (i:=i) (j:=j) (by decide)
      (sym_bend_small 2).first (lo:=-1/2) (hi:=5/4) (fun x hx => by
        apply sym_range_right
        have he : (leftB45:ℝ)/fastD45≤x :=
          (div_le_div_of_nonneg_right (by exact_mod_cast hB) (by positivity)).trans hx.1
        rw [show (leftB45:ℝ)/fastD45=1/2-width 2/2 by norm_num [leftB45,fastD45,width,dy]] at he
        exact he)
    norm_num at h
    exact h

theorem right_sample_energy45 : mixedEnergy fastD45 (sample fastD45 (approximant 0)) < 254 := by
  let K : ℕ := fastD45/128
  have hk : K≤fastD45 := by decide
  unfold mixedEnergy
  rw [← sum_range_add_sum_Ico _ hk]
  have hshort : (∑ i ∈ range K, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD45-i), ((fastD45:ℝ)*step (step (sample fastD45 (approximant 0)) i) 1 j)^2))
      ≤ (416/(fastD45:ℝ))^2*((K:ℝ)*((fastD45/16+2:ℕ):ℝ)+(K:ℝ)^2/2) := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (right_pair_bound45 i (right_short45 i)) (by positivity)).trans ?_
    simpa only [one_mul,mul_one,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.mul_one,mul_assoc,show (2:ℕ)*1=2 by decide] using support_short_sum fastD45 K (fastD45/16) 1 416 (by decide)
  have hh : (∑ i ∈ Ico K fastD45, 1/(i:ℝ)) ≤ 7*(319/420:ℝ) := by
    have h := harmonic_dyadic (2^36) 7 (by decide)
    rw [show 4*(2^36)=K by decide, show K*2^7=fastD45 by decide] at h
    exact h
  have hlong : (∑ i ∈ Ico K fastD45, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD45-i), ((fastD45:ℝ)*step (step (sample fastD45 (approximant 0)) i) 1 j)^2))
      ≤ (7/2:ℝ)^2*((fastD45/16+2:ℕ)*(101/100:ℝ)/K+7*(319/420:ℝ)) := by
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (right_pair_bound45 i (right_long45 i)) (by positivity)).trans ?_
    simpa only [one_mul,mul_one,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.mul_one,mul_assoc,show (2:ℕ)*1=2 by decide] using support_long_sum fastD45 K (fastD45/16) 1 (7/2) (by decide) hk _ hh
  refine (add_le_add hshort hlong).trans_lt ?_
  norm_num [fastD45,K]

theorem left_sample_energy45 : mixedEnergy fastD45 (sample fastD45 (sym 2)) < 284 := by
  let K : ℕ := fastD45/512
  let H : ℕ := fastD45/128
  have hk : K≤H := by decide
  have hhD : H≤fastD45 := by decide
  unfold mixedEnergy
  rw [← sum_range_add_sum_Ico _ hhD,← sum_range_add_sum_Ico _ hk]
  have hshort : (∑ i ∈ range K, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD45-i), ((fastD45:ℝ)*step (step (sample fastD45 (sym 2)) i) 1 j)^2))
      ≤ (832/(fastD45:ℝ))^2*((K:ℝ)*((fastD45/32+4:ℕ):ℝ)+2*(K:ℝ)^2/2) := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (left_pair_bound45 i (left_short45 i)) (by positivity)).trans ?_
    simpa only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_assoc,show (2:ℕ)*2=4 by decide,show (2:ℝ)*2=4 by norm_num] using support_short_sum fastD45 K (fastD45/32) 2 832 (by decide)
  have hh : (∑ i ∈ Ico K H,1/(i:ℝ)) ≤ 2*(319/420:ℝ) := by
    have h := harmonic_dyadic (2^34) 2 (by decide)
    rw [show 4*(2^34)=K by decide,show K*2^2=H by decide] at h
    exact h
  have hmid : (∑ i ∈ Ico K H, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD45-i), ((fastD45:ℝ)*step (step (sample fastD45 (sym 2)) i) 1 j)^2))
      ≤ (7/4:ℝ)^2*((fastD45/32+4:ℕ)*(101/100:ℝ)/K+2*(2*(319/420:ℝ))) := by
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (left_pair_bound45 i (fun j hj => left_mid45 i j (mem_Ico.mp hi).2 hj)) (by positivity)).trans ?_
    simpa only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_assoc,show (2:ℕ)*2=4 by decide,show (2:ℝ)*2=4 by norm_num] using support_long_sum H K (fastD45/32) 2 (7/4) (by decide) hk _ hh
  have hh' : (∑ i ∈ Ico H fastD45,1/(i:ℝ)) ≤ 7*(319/420:ℝ) := by
    have h := harmonic_dyadic (2^36) 7 (by decide)
    rw [show 4*(2^36)=H by decide,show H*2^7=fastD45 by decide] at h
    exact h
  have hfar : (∑ i ∈ Ico H fastD45, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD45-i), ((fastD45:ℝ)*step (step (sample fastD45 (sym 2)) i) 1 j)^2))
      ≤ (7/2:ℝ)^2*((fastD45/32+4:ℕ)*(101/100:ℝ)/H+2*(7*(319/420:ℝ))) := by
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (left_pair_bound45 i (left_long45 i)) (by positivity)).trans ?_
    simpa only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_assoc,show (2:ℕ)*2=4 by decide,show (2:ℝ)*2=4 by norm_num] using support_long_sum fastD45 H (fastD45/32) 2 (7/2) (by decide) hhD _ hh'
  refine (add_le_add (add_le_add hshort hmid) hfar).trans_lt ?_
  norm_num [fastD45,K,H]

#print axioms left_sample_energy45
#print axioms right_sample_energy45
end EHReflect.Resolution.Radius
