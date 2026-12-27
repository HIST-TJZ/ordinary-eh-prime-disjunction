import EHReflect.K91ThirdForce
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def phi91 (r m c : ℝ) := r^2+3*r+2+(2*r+3)*m+(m+1)^2+c*(r+1+m)

theorem correctedF_single91 (f : Parts→ℝ) (gS gD : ℝ) (n : ℕ) :
    correctedF91 f gS gD [n]=0 := by
  unfold correctedF91 thirdF91 corrF91
  rw [anchor f n,value_single]
  rcases n with _|_|n
  · norm_num [face,grade,chooseZ91,Z91,O91]
  · norm_num [face,grade,chooseZ91,Z91,O91]
  · simp [face,grade,chooseZ91,Z91,O91]

theorem corrF_interior91 (e gS gD : ℝ) (w : Word) (h0 : 0∉w) (h1 : 1∉w) :
    corrF91 e gS gD w=0 := by
  unfold corrF91 face chooseZ91 Z91 O91
  rw [List.count_eq_zero_of_not_mem h0,List.count_eq_zero_of_not_mem h1]
  ring

theorem third_span_fixed91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N : ℕ) (hN : 3≤N) (gS gD : ℝ)
    (hS : ∀ w : Word, 0<w.length → grade w=N-2 →
      |thirdS91 f w-gS|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (hD : ∀ w : Word, 2≤w.length → grade w=N-2 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1))=N) :
    |span (correctedF91 f gS gD) l r a b| ≤ 2*(N:ℝ)^3*δ*
      phi91 (node l r (a+b+1)).length (jointMean a b) (1/3+4*Real.log (N:ℝ)) := by
  let B := 2*(N:ℝ)^3*δ
  let c := (1/3:ℝ)+4*Real.log (N:ℝ)
  have hc : 0≤c := by dsimp [c]; have := Real.log_nonneg (show 1≤(N:ℝ) by exact_mod_cast (by omega : 1≤N)); linarith
  have h : ∀ l r a b, grade (node l r (a+b+1))≤N →
      |jump (fixedGrade91 (correctedF91 f gS gD) N) l (b::r) a +
      jump (fixedGrade91 (correctedF91 f gS gD) N) (l++[a]) r b -
      jump (fixedGrade91 (correctedF91 f gS gD) N) l r (a+b+1)| ≤
      B*((node l r (a+b+1)).length+1)*((node l r (a+b+1)).length+2+c) := by
    intro l r a b hgr
    rw [fixedGrade_triple91]
    by_cases he : grade (node l r (a+b+1))=N
    · rw [if_pos he]
      exact third_triple_force91 hf hs hδ N hN gS gD hS hD l r a b he
    · rw [if_neg he,abs_zero]
      have : 0≤B := by dsimp [B]; positivity
      positivity
  have h' := third_span_depth (show 0≤B by dsimp [B]; positivity) h l r a b hg.le
  rw [fixedGrade_span91,if_pos hg] at h'
  exact h'

theorem third_general_22n {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (n : ℕ) (hn : 2≤n)
    (hS : ∀ (k i : ℕ), i≤k → k+1≤n+5 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤n+5 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ) :
    |thirdF91 f [2,2,n]|≤
      2*((n:ℝ)+7)^3*δ*
      (phi91 2 (5/3) (1/3+4*Real.log ((n:ℝ)+7))+
       phi91 1 (29/20+depthMean n) (1/3+4*Real.log ((n:ℝ)+7))) := by
  let N := n+7
  have hN : 3≤N := by dsimp [N]; omega
  have hS' : ∀ w : Word, 0<w.length → grade w=N-2 →
      |thirdS91 f w-thirdS91 f [0]|≤2*(N:ℝ)*δ*(w.length-1:ℕ) := by
    intro w hw hg
    have he : N-2=n+5 := by dsimp [N]; omega
    have h := same_anchor91 hf hδ (n+5) hS w hw (by omega)
    refine h.trans ?_
    have hl : (n+5:ℕ)≤N := by dsimp [N]; omega
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by norm_num : (0:ℝ)≤2)) hδ) (Nat.cast_nonneg _)
  obtain ⟨gD,hD0⟩ := distinct_midpoint91 hf hs hδ (n+5) (by omega) hD
  have hD' : ∀ w : Word, 2≤w.length → grade w=N-2 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ) := by
    intro w hw hg
    have he : N-2=n+5 := by dsimp [N]; omega
    have h := hD0 w hw (by omega)
    refine h.trans ?_
    have hl : (n+5:ℕ)≤N := by dsimp [N]; omega
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by norm_num : (0:ℝ)≤2)) hδ) (Nat.cast_nonneg _)
  let gS := thirdS91 f [0]
  have hm1 : jointMean 2 2=5/3 := by norm_num [jointMean,depthMean]
  have hm2 : jointMean 5 n=29/20+depthMean n := by norm_num [jointMean,depthMean]
  have h1 := third_span_fixed91 hf hs hδ N hN gS gD hS' hD' [] [n] 2 2 (by simp [node,grade,N]; omega)
  have h2 := third_span_fixed91 hf hs hδ N hN gS gD hS' hD' [] [] 5 n (by simp [node,grade,N]; omega)
  rw [span,abs_sub_comm,hm1] at h1
  rw [span,abs_sub_comm,hm2] at h2
  change |correctedF91 f gS gD [2,2,n]-correctedF91 f gS gD [5,n]| ≤ _ at h1
  change |correctedF91 f gS gD [5,n]-correctedF91 f gS gD [5+n+1]| ≤ _ at h2
  rw [correctedF_single91] at h2
  have hb := (abs_sub_le (correctedF91 f gS gD [2,2,n]) (correctedF91 f gS gD [5,n]) 0).trans (add_le_add h1 h2)
  rw [sub_zero] at hb
  unfold correctedF91 at hb
  rw [corrF_interior91 _ _ _ _ (by simp; omega) (by simp; omega),sub_zero] at hb
  exact hb.trans_eq (by simp [node,N]; ring)

#print axioms third_general_22n
end EHReflect.Moments
