import EHReflect.RadiusFastProfile

/-! Direct support energy at the selected degree. No quadrature or log kernel. -/
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace EHReflect.Resolution.Radius
open Finset Moments Grid Four Mirror Set Weighted

def FastEnergy (L r : ℕ) (F : ℝ → ℝ) : Prop :=
  (↑((2:ℕ)^L):ℝ)^2 * (∑ n ∈ ranks r, markedMass (n+1) (2^L) (Grid.coeffs (2^L) 4 F)) < 512

theorem right_pair_bound (i : ℕ) {C : ℝ}
    (h : ∀ j, j+i<fastD → |(fastD:ℝ)*step (step (sample fastD (approximant 0)) i) 1 j|≤C) :
    (∑ j ∈ range (fastD-i), ((fastD:ℝ)*step (step (sample fastD (approximant 0)) i) 1 j)^2) ≤
      ((fastD/16+i+2:ℕ):ℝ)*C^2 := by
  have hs : activeBand fastD i rightA rightB ⊆ range (fastD-i) := filter_subset _ _
  refine (activeSum _ _ hs (right_support i) (fun j hj => h j (by have := mem_range.mp (hs hj);omega))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (show (activeBand fastD i rightA rightB).card ≤ fastD/16+i+2 from
    (activeBand_card fastD i rightA rightB (by decide)).trans
      (by rw [show rightB-rightA=fastD/16 by decide]))

theorem left_pair_bound (i : ℕ) {C : ℝ}
    (h : ∀ j, j+i<fastD → |(fastD:ℝ)*step (step (sample fastD (sym 2)) i) 1 j|≤C) :
    (∑ j ∈ range (fastD-i), ((fastD:ℝ)*step (step (sample fastD (sym 2)) i) 1 j)^2) ≤
      ((fastD/32+2*i+4:ℕ):ℝ)*C^2 := by
  have hs : activeBand fastD i leftA leftB ∪ activeBand fastD i leftC leftE ⊆
      range (fastD-i) := union_subset (filter_subset _ _) (filter_subset _ _)
  refine (activeSum _ _ hs (left_support i) (fun j hj => h j (by have := mem_range.mp (hs hj);omega))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (show (activeBand fastD i leftA leftB ∪ activeBand fastD i leftC leftE).card ≤
      fastD/32+2*i+4 from
    (activeTwo_card fastD i leftA leftB leftC leftE (by decide) (by decide)).trans
      (by rw [show leftB-leftA+(leftE-leftC)=fastD/32 by decide]))

theorem right_short (i j : ℕ) (hj : j+i<fastD) :
    |(fastD:ℝ)*step (step (sample fastD (approximant 0)) i) 1 j|≤832*(i/fastD) := by
  rw [change_step]
  have h := (approx_bend 0).gap (by decide : 0<fastD) hj
  norm_num [width,dy] at h
  exact h

theorem left_short (i j : ℕ) (hj : j+i<fastD) :
    |(fastD:ℝ)*step (step (sample fastD (sym 2)) i) 1 j|≤1664*(i/fastD) := by
  rw [change_step]
  have h := (sym_bend_small 2).gap (by decide : 0<fastD) hj
  norm_num [width,dy] at h
  exact h

theorem right_long (i j : ℕ) (hj : j+i<fastD) :
    |(fastD:ℝ)*step (step (sample fastD (approximant 0)) i) 1 j|≤7/2 := by
  have h := sampled_pair_range (D:=fastD) (i:=i) (j:=j) (by decide)
    (approx_bend 0).first (lo:=-7/2) (hi:=0) (fun x _ => approx_range 0 x)
  norm_num at h
  exact h

theorem left_long (i j : ℕ) (hj : j+i<fastD) :
    |(fastD:ℝ)*step (step (sample fastD (sym 2)) i) 1 j|≤7/2 := by
  have h := sampled_pair_range (D:=fastD) (i:=i) (j:=j) (by decide)
    (sym_bend_small 2).first (lo:=-9/4) (hi:=5/4) (fun x _ => sym_range 2 x)
  norm_num at h
  exact h

theorem left_mid (i j : ℕ) (hi : i<fastD/128) (hj : j+i<fastD) :
    |(fastD:ℝ)*step (step (sample fastD (sym 2)) i) 1 j|≤7/4 := by
  by_cases hC : j+i+1≤leftC
  · have h := sampled_pair_range (D:=fastD) (i:=i) (j:=j) (by decide)
      (sym_bend_small 2).first (lo:=-9/4) (hi:=-1/2) (fun x hx => by
        apply sym_range_left
        have he : x≤(leftC:ℝ)/fastD := hx.2.trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hC) (by positivity))
        rw [show (leftC:ℝ)/fastD=1/2+width 2/2 by norm_num [leftC,fastD,width,dy]] at he
        exact he)
    norm_num at h
    exact h
  · have hB : leftB≤j := by
      norm_num [fastD,leftB,leftC] at *
      omega
    have h := sampled_pair_range (D:=fastD) (i:=i) (j:=j) (by decide)
      (sym_bend_small 2).first (lo:=-1/2) (hi:=5/4) (fun x hx => by
        apply sym_range_right
        have he : (leftB:ℝ)/fastD≤x :=
          (div_le_div_of_nonneg_right (by exact_mod_cast hB) (by positivity)).trans hx.1
        rw [show (leftB:ℝ)/fastD=1/2-width 2/2 by norm_num [leftB,fastD,width,dy]] at he
        exact he)
    norm_num at h
    exact h

theorem right_sample_energy : mixedEnergy fastD (sample fastD (approximant 0)) < 450 := by
  let K : ℕ := fastD/256
  have hk : K≤fastD := by decide
  unfold mixedEnergy
  rw [← sum_range_add_sum_Ico _ hk]
  have hshort : (∑ i ∈ range K, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD-i), ((fastD:ℝ)*step (step (sample fastD (approximant 0)) i) 1 j)^2))
      ≤ (832/(fastD:ℝ))^2*((K:ℝ)*((fastD/16+2:ℕ):ℝ)+(K:ℝ)^2/2) := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (right_pair_bound i (right_short i)) (by positivity)).trans ?_
    simpa only [one_mul,mul_one,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.mul_one,mul_assoc,show (2:ℕ)*1=2 by decide] using support_short_sum fastD K (fastD/16) 1 832 (by decide)
  have hh : (∑ i ∈ Ico K fastD, 1/(i:ℝ)) ≤ 8*(319/420:ℝ) := by
    have h := harmonic_dyadic (2^71) 8 (by decide)
    rw [show 4*(2^71)=K by decide, show K*2^8=fastD by decide] at h
    exact h
  have hlong : (∑ i ∈ Ico K fastD, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD-i), ((fastD:ℝ)*step (step (sample fastD (approximant 0)) i) 1 j)^2))
      ≤ (7/2:ℝ)^2*((fastD/16+2:ℕ)*(101/100:ℝ)/K+8*(319/420:ℝ)) := by
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (right_pair_bound i (right_long i)) (by positivity)).trans ?_
    simpa only [one_mul,mul_one,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.mul_one,mul_assoc,show (2:ℕ)*1=2 by decide] using support_long_sum fastD K (fastD/16) 1 (7/2) (by decide) hk _ hh
  refine (add_le_add hshort hlong).trans_lt ?_
  norm_num [fastD,K]

theorem left_sample_energy : mixedEnergy fastD (sample fastD (sym 2)) < 400 := by
  let K : ℕ := fastD/1024
  let H : ℕ := fastD/128
  have hk : K≤H := by decide
  have hhD : H≤fastD := by decide
  unfold mixedEnergy
  rw [← sum_range_add_sum_Ico _ hhD,← sum_range_add_sum_Ico _ hk]
  have hshort : (∑ i ∈ range K, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD-i), ((fastD:ℝ)*step (step (sample fastD (sym 2)) i) 1 j)^2))
      ≤ (1664/(fastD:ℝ))^2*((K:ℝ)*((fastD/32+4:ℕ):ℝ)+2*(K:ℝ)^2/2) := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (left_pair_bound i (left_short i)) (by positivity)).trans ?_
    simpa only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_assoc,show (2:ℕ)*2=4 by decide,show (2:ℝ)*2=4 by norm_num] using support_short_sum fastD K (fastD/32) 2 1664 (by decide)
  have hh : (∑ i ∈ Ico K H,1/(i:ℝ)) ≤ 3*(319/420:ℝ) := by
    have h := harmonic_dyadic (2^69) 3 (by decide)
    rw [show 4*(2^69)=K by decide,show K*2^3=H by decide] at h
    exact h
  have hmid : (∑ i ∈ Ico K H, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD-i), ((fastD:ℝ)*step (step (sample fastD (sym 2)) i) 1 j)^2))
      ≤ (7/4:ℝ)^2*((fastD/32+4:ℕ)*(101/100:ℝ)/K+2*(3*(319/420:ℝ))) := by
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (left_pair_bound i (fun j hj => left_mid i j (mem_Ico.mp hi).2 hj)) (by positivity)).trans ?_
    simpa only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_assoc,show (2:ℕ)*2=4 by decide,show (2:ℝ)*2=4 by norm_num] using support_long_sum H K (fastD/32) 2 (7/4) (by decide) hk _ hh
  have hh' : (∑ i ∈ Ico H fastD,1/(i:ℝ)) ≤ 7*(319/420:ℝ) := by
    have h := harmonic_dyadic (2^72) 7 (by decide)
    rw [show 4*(2^72)=H by decide,show H*2^7=fastD by decide] at h
    exact h
  have hfar : (∑ i ∈ Ico H fastD, (1/(i:ℝ)^2)*
      (∑ j ∈ range (fastD-i), ((fastD:ℝ)*step (step (sample fastD (sym 2)) i) 1 j)^2))
      ≤ (7/2:ℝ)^2*((fastD/32+4:ℕ)*(101/100:ℝ)/H+2*(7*(319/420:ℝ))) := by
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (left_pair_bound i (left_long i)) (by positivity)).trans ?_
    simpa only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_assoc,show (2:ℕ)*2=4 by decide,show (2:ℝ)*2=4 by norm_num] using support_long_sum fastD H (fastD/32) 2 (7/2) (by decide) hhD _ hh'
  refine (add_le_add (add_le_add hshort hmid) hfar).trans_lt ?_
  norm_num [fastD,K,H]

#print axioms left_sample_energy
#print axioms right_sample_energy
end EHReflect.Resolution.Radius
