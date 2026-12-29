import EHReflect.K91PaidExpWeighted
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid

theorem smallTwoWeighted91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (hd : Bounded (integralMom (error f)) 4 (4*δ) 0) :
    |integralMom f [1,1]-f [1]| ≤ 3*25*δ := by
  let F := corrected (integralMom f) (integralMom (error f) [0])
  have h := bound_second91 (anchor (error f)) hδ (integral_source hf hs 4) hd
  have H := spanBound91 (show 0≤2*(4:ℝ)^2*δ by positivity) h [] [] 1 1 (by norm_num [node,grade])
  rw [spanAffine91] at H
  change |F [3]-F [1,1]| ≤ _ at H
  have hF (w : Word) (hw : 0∉w) : F w=integralMom f w := by
    simp [F,corrected,face,List.count_eq_zero_of_not_mem hw]
  rw [hF [3] (by decide),hF [1,1] (by decide),anchor f 3,value_single,abs_sub_comm] at H
  norm_num [affinePrice91,tau91,sigma91,gg91,harmonic91,node] at H
  linarith only [H,hδ]

theorem smallFourWeighted91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (hd : Bounded (integralMom (error f)) 8 (8*δ) 0) :
    |integralMom f [1,1,1,1]-f [1]| ≤ 3*649*δ := by
  let F := corrected (integralMom f) (integralMom (error f) [0])
  have h := bound_second91 (anchor (error f)) hδ (integral_source hf hs 8) hd
  have hB : 0≤2*(8:ℝ)^2*δ := by positivity
  have H1 := spanBound91 hB h [] [] 3 3 (by norm_num [node,grade])
  have H2 := spanBound91 hB h [] [3] 1 1 (by norm_num [node,grade])
  have H3 := spanBound91 hB h [1,1] [] 1 1 (by norm_num [node,grade])
  rw [spanAffine91] at H1 H2 H3
  change |F [7]-F [3,3]| ≤ _ at H1
  change |F [3,3]-F [1,1,3]| ≤ _ at H2
  change |F [1,1,3]-F [1,1,1,1]| ≤ _ at H3
  have hF (w : Word) (hw : 0∉w) : F w=integralMom f w := by
    simp [F,corrected,face,List.count_eq_zero_of_not_mem hw]
  rw [hF [7] (by decide),hF [3,3] (by decide),anchor f 7,value_single] at H1
  rw [hF [3,3] (by decide),hF [1,1,3] (by decide)] at H2
  rw [hF [1,1,3] (by decide),hF [1,1,1,1] (by decide)] at H3
  norm_num [affinePrice91,tau91,sigma91,gg91,harmonic91,node] at H1 H2 H3
  rw [abs_sub_comm] at H1 H2 H3
  have HH : |integralMom f [1,1,1,1]-f [1]| ≤
      |integralMom f [1,1,1,1]-integralMom f [1,1,3]|+
      |integralMom f [1,1,3]-integralMom f [3,3]|+
      |integralMom f [3,3]-f [1]| := by
    exact (abs_sub_le _ (integralMom f [3,3]) _).trans
      (add_le_add_right (abs_sub_le _ (integralMom f [1,1,3]) _) _)
  linarith only [H1,H2,H3,HH,hδ]

theorem smallTwoEven91 {c : Parts→ℝ} (hc : AllTests c) (hs : SymmetricTest c)
    {M δ : ℝ} (hδ : 0≤δ) (hd : Bounded (integralMom (error (signed M c))) 4 (4*δ) 0) :
    integralMom c [1,1] ≤ 2*M-c [1]+3*25*δ := by
  have H := smallTwoWeighted91 (signed_all hc M) (signed_sym hs M) hδ hd
  rw [←even_moment hc M (by decide : 0<([1,1]:Word).length) (by decide : Even ([1,1]:Word).length)] at H
  linarith only [(abs_le.mp H).2]

theorem smallFourEven91 {c : Parts→ℝ} (hc : AllTests c) (hs : SymmetricTest c)
    {M δ : ℝ} (hδ : 0≤δ) (hd : Bounded (integralMom (error (signed M c))) 8 (8*δ) 0) :
    integralMom c [1,1,1,1] ≤ 2*M-c [1]+3*649*δ := by
  have H := smallFourWeighted91 (signed_all hc M) (signed_sym hs M) hδ hd
  rw [←even_moment hc M (by decide : 0<([1,1,1,1]:Word).length) (by decide : Even ([1,1,1,1]:Word).length)] at H
  linarith only [(abs_le.mp H).2]
#print axioms smallTwoEven91
#print axioms smallFourEven91
end EHReflect.Moments.Coupled
