import EHReflect.K91PaidExp
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid MeasureTheory
theorem aggregateMomentWeighted91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (alpha : ℕ → Bool → ℕ → ℝ) (ha : ∀ k p r, 0≤alpha k p r)
    (k : ℕ) (hk : 0<k) (p : Bool) (hd : Bounded (integralMom (error f)) k ((k:ℝ)*δ) 0) :
    |Law91 (integralMom f) [] k p-ap91 k p*f [1]| ≤
      ap91 k p * (2*(k:ℝ)^2*δ*chainFee91 alpha k k p 1) := by
  let E := integralMom (error f) [0]
  let F := corrected (integralMom f) E
  have H := Law_drift91 F (corrected_perm91 (fun w v hp => integralMom_perm91 hf hs hp) E)
    k [] k p hk le_rfl
  have hbound := bound_second91 (anchor (error f)) hδ (integral_source hf hs k)
      hd
  have hg : grade (node [] [] (k-1)) ≤ k := by rw [node_grade]; simp [grade]; omega
  have H' := chainFeeBound91 (show 0 ≤ 2*(k:ℝ)^2*δ by positivity)
    hbound alpha ha k [] k p hg
  have haF : F (node [] [] (k-1))=f [1] := by
    have he := correct_anchor (anchor f) E (k-1)
    change F [k-1]=f [1]
    rw [show F [k-1]=F [0] from he]
    simp [F,corrected,face,grade,value_single]
  rw [haF,show Law91 F [] k p=Law91 (integralMom f) [] k p from Law_correct91 _ _ _ _] at H
  rw [← H,abs_mul,abs_of_nonneg (ap91_nn _ _)]
  exact mul_le_mul_of_nonneg_left H' (ap91_nn _ _)

theorem signedLawBoundWeighted91 {c : Parts → ℝ} (hc : AllTests c) (hs : SymmetricTest c)
    {M δ : ℝ} (hδ : 0≤δ)
    (alpha : ℕ → Bool → ℕ → ℝ) (ha : ∀ k p r,0≤alpha k p r)
    (k : ℕ) (hk : 0<k) (p : Bool) (hd : Bounded (integralMom (error (signed M c))) k ((k:ℝ)*δ) 0) :
    Law91 (integralMom c) [] k p ≤
      ap91 k p*((if p then c [1] else 2*M-c [1]) +
        2*(k:ℝ)^2*δ*chainFee91 alpha k k p 1) := by
  have hh := aggregateMomentWeighted91 (signed_all hc M) (signed_sym hs M) hδ alpha ha k hk p hd
  rw [Law_signed91 hc M k hk p,signed_single] at hh
  have h1 := (abs_le.mp hh).1
  have h2 := (abs_le.mp hh).2
  cases p <;> simp at h1 h2 ⊢ <;> linarith only [h1,h2]



theorem wordBoundTailWeighted91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ)
    {w : Word} (hw : 0<w.length) (hp : 0∉w) {k : ℕ} (hg : grade w=k)
    (hk : 185≤k) (hd : Bounded (integralMom (error f)) k ((k:ℝ)*δ) 0) :
    |integralMom f w-f [1]| ≤ (17/5)*(k:ℝ)^4*δ := by
  have hsecond := bound_second (anchor _) hδ (integral_source hf hs k) hd
  have H0 := second (correct_anchor (anchor _) _) hsecond (by positivity)
    (show (k:ℝ)≤2^(k/16) by exact_mod_cast largeGradePow91 k hk) w hw hg.le
  have h₀ : face [0] = 0 := by simp [face,grade]
  have h₃ : face w = 0 := by simp [face,List.count_eq_zero_of_not_mem hp]
  simp only [corrected,h₀,h₃,mul_zero,sub_zero,value_single] at H0
  have H : |integralMom f w-f [1]| ≤ 9*(k:ℝ)^2*w.length*(w.length+1+4*((k/16:ℕ):ℝ))*δ := by
    exact H0.trans_eq (by ring)
  have aux (l : Word) (h : 0∉l) : l.length≤l.sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.mem_cons,not_or] at h
      simp only [List.length_cons,List.sum_cons]
      have hh := ih h.2
      omega
  have hlen := aux w hp
  have hr : 2*w.length≤k := by simp only [grade] at hg; omega
  have hr' : (w.length:ℝ)≤(k:ℝ)/2 := by
    have hh : (2:ℝ)*w.length≤k := by exact_mod_cast hr
    linarith
  have hG : ((k/16:ℕ):ℝ)≤(k:ℝ)/16 := by
    have hh : (16:ℝ)*(k/16:ℕ)≤k := by exact_mod_cast (show 16*(k/16)≤k by have hh := Nat.div_mul_le_self k 16; omega)
    linarith
  have hh : (w.length:ℝ)+1+4*((k/16:ℕ):ℝ) ≤ 3*(k:ℝ)/4+1 := by linarith
  have hmul := mul_le_mul hr' hh (by positivity) (by positivity)
  have hk' : (185:ℝ)≤k := by exact_mod_cast hk
  have hsmall : 9*((k:ℝ)/2*(3*(k:ℝ)/4+1)) ≤ (17/5)*(k:ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0≤(k:ℝ) by positivity) (sub_nonneg.mpr hk')]
  refine H.trans ?_
  apply mul_le_mul_of_nonneg_right _ hδ
  calc
    _ ≤ 9*(k:ℝ)^2*((k:ℝ)/2*(3*(k:ℝ)/4+1)) := by nlinarith only [mul_le_mul_of_nonneg_left hmul (show 0≤9*(k:ℝ)^2 by positivity)]
    _ = (k:ℝ)^2*(9*((k:ℝ)/2*(3*(k:ℝ)/4+1))) := by ring
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq (by ring)

theorem rankLaw_tailWeighted91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ)
    (r k : ℕ) (hk : 185≤k) (hd : Bounded (integralMom (error f)) k ((k:ℝ)*δ) 0) :
    |rankLaw91 (integralMom f) [] r k - f [1]*rankLaw91 (fun _=>1) [] r k| ≤
      ((17/5)*(k:ℝ)^4*δ)*rankLaw91 (fun _=>1) [] r k := by
  by_cases hr : r=0
  · subst r
    simp [rankLaw_zero91 _ _ (by omega : k≠0)]
  unfold rankLaw91
  simp only [List.nil_append,← mul_div_assoc,← sub_div,abs_div,abs_of_nonneg (show 0≤(r.factorial:ℝ) by positivity)]
  rw [mul_sum,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro w hw
  by_cases hz : partitionWeight91 w=0
  · simp [hz]
  · have hpos : 0 ∉ w.map (fun i=>i-1) := by
      intro h
      obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact hz (weight_lowzero91 w i (by omega) hi)
    have hsize : 0∉w := fun h=>hz (weight_lowzero91 w 0 (Or.inl rfl) h)
    have hg : grade (w.map (fun i=>i-1))=k := (gradeSize91 w hsize).trans (Grid.mem.mp hw).2
    have hlen : 0<(w.map (fun i=>i-1)).length := by rw [List.length_map,(Grid.mem.mp hw).1]; omega
    have H := wordBoundTailWeighted91 hf hs hδ hlen hpos hg hk hd
    rw [mul_one,show partitionWeight91 w*integralMom f (w.map (fun i=>i-1))-f [1]*partitionWeight91 w =
      partitionWeight91 w*(integralMom f (w.map (fun i=>i-1))-f [1]) by ring,abs_mul,abs_of_nonneg (partitionWeight_nn91 _)]
    exact (mul_le_mul_of_nonneg_left H (partitionWeight_nn91 _)).trans_eq (by ring)

theorem Law_tailWeighted91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ)
    (k : ℕ) (hk : 185≤k) (p : Bool) (hd : Bounded (integralMom (error f)) k ((k:ℝ)*δ) 0) :
    |Law91 (integralMom f) [] k p-ap91 k p*f [1]| ≤ ap91 k p*((17/5)*(k:ℝ)^4*δ) := by
  rw [← Law_const91 [] k p]
  unfold Law91 parityLaw91
  rw [mul_comm _ (f [1]),mul_sum,← sum_sub_distrib,mul_comm,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro r hr
  by_cases h : decide (r%2=1)=p
  · simp only [h,if_true]
    exact rankLaw_tailWeighted91 hf hs hδ r k hk hd
  · simp [h]

theorem signedLawTailWeighted91 {c : Parts → ℝ} (hc : AllTests c) (hs : SymmetricTest c)
    {M δ : ℝ} (hδ : 0≤δ)
    (k : ℕ) (hk : 185≤k) (p : Bool) (hd : Bounded (integralMom (error (signed M c))) k ((k:ℝ)*δ) 0) :
    Law91 (integralMom c) [] k p ≤
      ap91 k p*((if p then c [1] else 2*M-c [1])+(17/5)*(k:ℝ)^4*δ) := by
  have hh := Law_tailWeighted91 (signed_all hc M) (signed_sym hs M) hδ k hk p hd
  rw [Law_signed91 hc M k (by omega) p,signed_single] at hh
  have h1 := (abs_le.mp hh).1
  have h2 := (abs_le.mp hh).2
  cases p <;> simp at h1 h2 ⊢ <;> linarith only [h1,h2]



theorem paidGradeWeighted91 {c : Parts → ℝ} (hc : AllTests c) (hs : SymmetricTest c)
    {M δ B : ℝ} (hδ : 0≤δ) (hB : 0≤B) (k : ℕ) (hk : 0<k) (p : Bool)
    (hb : (if p then c [1] else 2*M-c [1])≤B)
    (hodd : p=true → B=0)
    (hd : Bounded (integralMom (error (signed M c))) k ((k:ℝ)*δ) 0) :
    8*Law91 (integralMom c) [] k p ≤ B+3*(k:ℝ)^2*δ*hBound91 k p := by
  have hbase :
      8*ap91 k p*(if p then c [1] else 2*M-c [1]) ≤ B := by
    have H := mul_le_mul_of_nonneg_left hb (show 0≤8*ap91 k p from mul_nonneg (by norm_num) (ap91_nn _ _))
    cases p
    · exact H.trans (by simpa using mul_le_mul_of_nonneg_right (apEvenUpper91 k hk) hB)
    · rw [hodd rfl] at H ⊢
      simpa using H
  by_cases hsmall : k≤184
  · have H := signedLawBoundWeighted91 hc hs hδ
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
    have H := signedLawTailWeighted91 hc hs hδ k hk' p hd
    have hap := apGreatUpper91 k hk' p
    have hX := mul_le_mul_of_nonneg_right hap (show 0≤(17/5)*(k:ℝ)^4*δ by positivity)
    unfold hBound91
    rw [if_neg hsmall]
    have he : (101/100:ℝ)*((17/5)*(k:ℝ)^4*δ) ≤ 3*(k:ℝ)^2*δ*(23/20*((k:ℝ)^2)) := by
      nlinarith only [show 0≤(k:ℝ)^4*δ by positivity]
    nlinarith only [H,hbase,hX,he]


end EHReflect.Moments.Coupled
namespace EHReflect
open Finset Moments Moments.Coupled
theorem paidExpWeighted91 {u : ℝ} (hu : 0<u)
    {c : Parts → ℝ} (hc : AllTests c) (hnn : ∀ l,0≤c l) (hs : SymmetricTest c)
    {M D0 D1 B : ℝ} (h0 : 0≤D0) (h1 : 0≤D1) (hB : 0≤B)
    (R : ℕ) (p : Bool)
    (hb : (if p then c [1] else 2*M-c [1])≤B) (hodd : p=true → B=0)
    (h : ∀ k : ℕ,0<k→Bounded (integralMom (error (signed M c))) k ((k:ℝ)*(D0+D1*k)) 0) :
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
      have HH := paidGradeWeighted91 hc hs (show 0≤D0+D1*((j+1:ℕ):ℝ) by positivity) hB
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

#print axioms paidExpWeighted91
end EHReflect
