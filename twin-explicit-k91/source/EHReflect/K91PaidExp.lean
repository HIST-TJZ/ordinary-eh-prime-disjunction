import EHReflect.K91PoisAggregate
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Filter Topology MeasureTheory

theorem apEvenUpper91 (k : ℕ) (hk : 0<k) : 8*ap91 k false≤1 := by
  by_cases h : k=1
  · subst k; norm_num [ap91]
  · unfold ap91
    simp only [Nat.ne_of_gt hk,h,if_false,Bool.false_eq_true,one_mul]
    have hh : (1:ℝ)≤k := by exact_mod_cast hk
    have hn : ((1:ℝ)-k)/(2:ℝ)^(k+1)≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (by positivity)
    linarith

theorem apGreatUpper91 (k : ℕ) (hk : 185≤k) (p : Bool) : 8*ap91 k p≤101/100 := by
  have aux (k : ℕ) (hk : 13≤k) : 400*(k-1)≤2^k := by
    induction k,hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      omega
  have H : (400:ℝ)*((k:ℝ)-1)≤2^k := by
    have hh : (400:ℝ)*((k-1:ℕ):ℝ)≤2^k := by exact_mod_cast aux k (by omega)
    simpa only [Nat.cast_sub (by omega : 1≤k),Nat.cast_one] using hh
  by_cases hp : p=false
  · subst p; exact (apEvenUpper91 k (by omega)).trans (by norm_num)
  · have hp' : p=true := by cases p <;> simp_all
    subst p
    unfold ap91
    simp only [show k≠0 by omega,show k≠1 by omega,if_false,if_true]
    have hh : (k:ℝ)-1 ≤ (1/800:ℝ)*(2:ℝ)^(k+1) := by rw [pow_succ]; linarith only [H]
    have hh' : (((k:ℝ)-1)/(2:ℝ)^(k+1))≤1/800 :=
      (div_le_iff₀ (by positivity)).mpr hh
    rw [show -(1:ℝ)*(1-k)=k-1 by ring]
    linarith only [hh']

theorem alphaTree_nn91 (k : ℕ) (p : Bool) : 0≤(alphaNum91 treeI91 k p:ℝ) := by
  simp [alphaNum91,step91_nn]

theorem paidGrade91 {c : Parts → ℝ} (hc : AllTests c) (hs : SymmetricTest c)
    {M δ B : ℝ} (hδ : 0≤δ) (hB : 0≤B) (k : ℕ) (hk : 0<k) (p : Bool)
    (hb : (if p then c [1] else 2*M-c [1])≤B)
    (hodd : p=true → B=0)
    (hd : LocalPoint91 (error (signed M c)) δ k) :
    8*Law91 (integralMom c) [] k p ≤ B+3*(k:ℝ)^2*δ*hBound91 k p := by
  have hbase :
      8*ap91 k p*(if p then c [1] else 2*M-c [1]) ≤ B := by
    have H := mul_le_mul_of_nonneg_left hb (show 0≤8*ap91 k p from mul_nonneg (by norm_num) (ap91_nn _ _))
    cases p
    · exact H.trans (by simpa using mul_le_mul_of_nonneg_right (apEvenUpper91 k hk) hB)
    · rw [hodd rfl] at H ⊢
      simpa using H
  by_cases hsmall : k≤184
  · have H := signedLawBoundLocal91 hc hs hδ
      (fun k p _=>(alphaNum91 treeI91 k p:ℝ)) (fun k p _=>alphaTree_nn91 k p)
      k hk p hd
    have H' := chainBoundAffine91 treeCert91 k k 1 p hsmall le_rfl
    have Haff : chainFee91 (fun k p _=>(alphaNum91 treeI91 k p:ℝ)) k k p 1 ≤
        ((treeA91 k p:ℝ)+treeC91 k p)/scaleInt91 := by
      simpa [fromScaled91,← add_div] using H'
    have HH := hScaledUpper91 k hsmall p
    unfold hBound91
    rw [if_pos hsmall]
    have hX := mul_le_mul_of_nonneg_left Haff (show 0≤8*ap91 k p*(2*(k:ℝ)^2*δ) from mul_nonneg (mul_nonneg (by norm_num) (ap91_nn _ _)) (by positivity))
    have hY := mul_le_mul_of_nonneg_left HH (show 0≤3*(k:ℝ)^2*δ by positivity)
    calc
      8*Law91 (integralMom c) [] k p ≤ 8*(ap91 k p*((if p then c [1] else 2*M-c [1])+2*(k:ℝ)^2*δ*chainFee91 (fun k p _=>(alphaNum91 treeI91 k p:ℝ)) k k p 1)) := mul_le_mul_of_nonneg_left H (by norm_num)
      _ = 8*ap91 k p*(if p then c [1] else 2*M-c [1])+8*ap91 k p*(2*(k:ℝ)^2*δ)*chainFee91 (fun k p _=>(alphaNum91 treeI91 k p:ℝ)) k k p 1 := by ring
      _ ≤ B+8*ap91 k p*(2*(k:ℝ)^2*δ)*(((treeA91 k p:ℝ)+(treeC91 k p))/scaleInt91) := add_le_add hbase hX
      _ = B+3*(k:ℝ)^2*δ*(8*ap91 k p*(2/3)*((treeA91 k p:ℝ)+(treeC91 k p))/scaleInt91) := by ring
      _ ≤ _ := add_le_add_left hY B
  · have hk' : 185≤k := by omega
    have H := signedLawTailSharp91 hc hs hδ k hk' p hd
    have hap := apGreatUpper91 k hk' p
    have hX := mul_le_mul_of_nonneg_right hap (show 0≤(17/5)*(k:ℝ)^4*δ by positivity)
    unfold hBound91
    rw [if_neg hsmall]
    have he : (101/100:ℝ)*((17/5)*(k:ℝ)^4*δ) ≤ 3*(k:ℝ)^2*δ*(23/20*((k:ℝ)^2)) := by
      nlinarith only [show 0≤(k:ℝ)^4*δ by positivity]
    nlinarith only [H,hbase,hX,he]

theorem poisMassCap91 (K : ℕ) :
    Real.exp (-130)*∑ j∈range K,pois91 j≤1 := by
  have H : HasSum pois91 (Real.exp 130) := by
    unfold pois91
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have hh := H.summable.sum_le_tsum (range K) (fun j _=>pois_nn91 _)
  rw [H.tsum_eq] at hh
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  norm_num

end EHReflect.Moments.Coupled

namespace EHReflect
open Finset Moments Moments.Coupled
theorem paidExp91 {u : ℝ} (hu : 0<u)
    {c : Parts → ℝ} (hc : AllTests c) (hnn : ∀ l,0≤c l) (hs : SymmetricTest c)
    {M D0 D1 B : ℝ} (h0 : 0≤D0) (h1 : 0≤D1) (hB : 0≤B)
    (R : ℕ) (p : Bool)
    (hb : (if p then c [1] else 2*M-c [1])≤B) (hodd : p=true → B=0)
    (h : ∀ k : ℕ,0<k→LocalPoint91 (error (signed M c)) (D0+D1*k) k) :
    (∑ n∈range R,if decide ((n+1)%2=1)=p then
      natInt n u 1 (fun l=> rankSq (exp91 65) l*c l) else 0) ≤
      (65/4)*(B+3*(D0*(M2cap91 p:ℝ)+D1*(M3cap91 p:ℝ))) := by
  apply expAggregate91 (by norm_num) hu hc hnn R p
  intro K
  cases K with
  | zero => simp; positivity
  | succ K =>
    rw [sum_range_succ']
    have hzero : prefactor91 65 0=0 := by simp [prefactor91]
    rw [hzero,zero_mul,add_zero]
    rw [show -2*(65:ℝ)= -130 by norm_num]
    have H (j : ℕ) :
        prefactor91 65 (j+1)*Law91 (integralMom c) [] (j+1) p ≤
          (65/4)*pois91 j*(B+3*((j:ℝ)+1)^2*(D0+D1*((j:ℝ)+1))*hBound91 (j+1) p) := by
      have HH := paidGrade91 hc hs (show 0≤D0+D1*((j+1:ℕ):ℝ) by positivity) hB
        (j+1) (by omega) p hb hodd (h (j+1) (by omega))
      have he : prefactor91 65 (j+1)=130*pois91 j := by
        simp only [prefactor91,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,pois91,pow_succ]
        congr 1
        ring
      rw [he]
      push_cast at HH
      nlinarith only [mul_le_mul_of_nonneg_left HH (show 0≤(65/4)*pois91 j from mul_nonneg (by norm_num) (pois_nn91 _))]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun j hj=>H j)) (Real.exp_pos _).le).trans ?_
    have hM := poisMassCap91 K
    have h2 := poisAggregateCap91 K 2 p (Or.inl rfl)
    have h3 := poisAggregateCap91 K 3 p (Or.inr rfl)
    simp only [finalCap91,if_true,show (3:ℕ)≠2 by decide,if_false] at h2 h3
    have hh : Real.exp (-130)*(∑ j∈range K,(65/4)*pois91 j*
        (B+3*((j:ℝ)+1)^2*(D0+D1*((j:ℝ)+1))*hBound91 (j+1) p)) =
       (65/4)*(B*(Real.exp (-130)*∑ j∈range K,pois91 j)+
         3*(D0*(∑ j∈range K,Real.exp (-130)*pois91 j*((j:ℝ)+1)^2*hBound91 (j+1) p) +
           D1*(∑ j∈range K,Real.exp (-130)*pois91 j*((j:ℝ)+1)^3*hBound91 (j+1) p))) := by
      simp only [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      ring
    norm_num at hM h2 h3 ⊢
    rw [hh]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left hM hB,mul_le_mul_of_nonneg_left h2 h0,mul_le_mul_of_nonneg_left h3 h1]

#print axioms paidExp91
end EHReflect
