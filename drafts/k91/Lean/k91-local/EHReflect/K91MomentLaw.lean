import EHReflect.K91LawDrift
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid

theorem corrected_perm91 {F : Word → ℝ} (hF : ∀ w v,w.Perm v → F w=F v) (E : ℝ) :
    ∀ w v,w.Perm v → corrected F E w=corrected F E v := by
  intro w v hp
  unfold corrected face
  rw [hF _ _ hp,show grade w=grade v by simp only [grade,hp.length_eq,hp.sum_eq],hp.count_eq]

theorem weight_lowzero91 (w : Word) (i : ℕ) (hi : i=0 ∨ i=1) (hw : i∈w) :
    partitionWeight91 w=0 := by
  unfold partitionWeight91
  apply List.prod_eq_zero
  exact List.mem_map.mpr ⟨i,hw,by rcases hi with rfl|rfl <;> simp [q91_zero,q91_one]⟩

theorem rankLaw_correct91 (F : Word → ℝ) (E : ℝ) (n k : ℕ) :
    rankLaw91 (corrected F E) [] n k=rankLaw91 F [] n k := by
  unfold rankLaw91
  congr 1
  apply sum_congr rfl
  intro w hw
  by_cases h : partitionWeight91 w=0
  · simp [h]
  · have hz : 0 ∉ w.map (fun i => i-1) := by
      intro hh
      obtain ⟨i,hi,he⟩ := List.mem_map.mp hh
      exact h (weight_lowzero91 w i (by omega) hi)
    have he : face (w.map (fun i => i-1))=0 := by
      simp [face,List.count_eq_zero_of_not_mem hz]
    simp [corrected,he]

theorem Law_correct91 (F : Word → ℝ) (E : ℝ) (k : ℕ) (p : Bool) :
    Law91 (corrected F E) [] k p=Law91 F [] k p := by
  unfold Law91 parityLaw91
  apply sum_congr rfl
  intro r hr
  rw [rankLaw_correct91]

theorem aggregateMoment91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : Pointwise (error f) δ)
    (alpha : ℕ → Bool → ℕ → ℝ) (ha : ∀ k p r, 0≤alpha k p r)
    (k : ℕ) (hk : 0<k) (p : Bool) :
    |Law91 (integralMom f) [] k p-ap91 k p*f [1]| ≤
      ap91 k p * (2*(k:ℝ)^2*δ*chainFee91 alpha k k p 1) := by
  let E := integralMom (error f) [0]
  let F := corrected (integralMom f) E
  have H := Law_drift91 F (corrected_perm91 (fun w v hp => integralMom_perm91 hf hs hp) E)
    k [] k p hk le_rfl
  have hbound := bound_second91 (anchor (error f)) hδ (integral_source hf hs k)
      (bound_first hf.error_all hδ hd k)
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

#print axioms aggregateMoment91
end EHReflect.Moments.Coupled
