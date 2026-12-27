import EHReflect.K91ThirdFaceF
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

theorem jump_correctedF91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (gS gD : ℝ) (l r : Word) (n : ℕ) :
    jump (correctedF91 f gS gD) l r (n+1)=
      ((grade (parent l r n):ℝ)-1)*(correctedE91 f gS gD (n::(l++r))-thirdE91 f [0]) := by
  rw [jump_succ,correctedF_split91 hf hs,coeff,←mul_assoc,mul_div_cancel₀]
  positivity

theorem correctedE_cut91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N G : ℕ) (hGN : G≤N) (gS gD : ℝ)
    (hS : ∀ w : Word, 0<w.length → grade w=G-1 →
      |thirdS91 f w-gS|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (hD : ∀ w : Word, 2≤w.length → grade w=G-1 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (l r : Word) (a b : ℕ) (hg : grade (node [] (l++r) (a+b+1))=G) :
    |correctedE91 f gS gD (a::(l++b::r))-correctedE91 f gS gD ((a+b+1)::(l++r))|≤
      2*(N:ℝ)^2*δ*(2*(node [] (l++r) (a+b+1)).length+1/3+4*Real.log (N:ℝ)) := by
  rw [correctedE_tail_perm91 hf hs gS gD a List.perm_middle]
  have h := correctedE_span91 hf hs hδ N G hGN gS gD hS hD [] (l++r) a b hg
  rw [span,abs_sub_comm] at h
  exact h

theorem third_triple_force91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N : ℕ) (hN : 3≤N) (gS gD : ℝ)
    (hS : ∀ w : Word, 0<w.length → grade w=N-2 →
      |thirdS91 f w-gS|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (hD : ∀ w : Word, 2≤w.length → grade w=N-2 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1))=N) :
    |jump (correctedF91 f gS gD) l (b::r) a + jump (correctedF91 f gS gD) (l++[a]) r b -
        jump (correctedF91 f gS gD) l r (a+b+1)| ≤
      2*(N:ℝ)^3*δ*((node l r (a+b+1)).length+1)*
        ((node l r (a+b+1)).length+2+(1/3+4*Real.log (N:ℝ))) := by
  let R := (node l r (a+b+1)).length
  let B := 2*(N:ℝ)^2*δ
  let c := (1/3:ℝ)+4*Real.log (N:ℝ)
  let E := fun w=>correctedE91 f gS gD w-thirdE91 f [0]
  have hB : 0≤B := by dsimp [B]; positivity
  have hc : 0≤c := by dsimp [c]; have := Real.log_nonneg (show 1≤(N:ℝ) by exact_mod_cast (by omega : 1≤N)); linarith
  have hR : (1:ℝ)≤R := by exact_mod_cast (by simp [R,node_len] : 1≤R)
  have hgn : (N:ℝ)-1≤N := by linarith
  have hg0 : 0≤(N:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1≤N))
  have hmul : ∀ x:ℝ, |x|≤B*((R:ℝ)+1)*(R+2+c) →
      |((N:ℝ)-1)*x|≤2*(N:ℝ)^3*δ*(R+1)*(R+2+c) := by
    intro x hx
    rw [abs_mul,abs_of_nonneg hg0]
    refine (mul_le_mul_of_nonneg_left hx hg0).trans ?_
    refine (mul_le_mul_of_nonneg_right hgn (by positivity : 0≤B*((R:ℝ)+1)*(R+2+c))).trans_eq ?_
    dsimp [B]; ring
  have hSS : ∀ w : Word, 0<w.length → grade w=N-1-1 →
      |thirdS91 f w-gS|≤2*(N:ℝ)*δ*(w.length-1:ℕ) := by
    intro w hw hg; exact hS w hw (by omega)
  have hDD : ∀ w : Word, 2≤w.length → grade w=N-1-1 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ) := by
    intro w hw hg; exact hD w hw (by omega)
  have anchorE : ∀ w : Word, 0<w.length → grade w=N-1 →
      |E w|≤B*((w.length:ℝ)-1)*(w.length+c) := by
    intro w hw hg
    exact (correctedE_anchor91 hf hs hδ N (N-1) (by omega) gS gD hSS hDD w hw hg).trans_eq (by dsimp [B,c]; ring)
  have cutE : ∀ (u v : Word) (a b : ℕ), grade (node [] (u++v) (a+b+1))=N-1 →
      |E (a::(u++b::v))-E ((a+b+1)::(u++v))| ≤
      B*(2*(node [] (u++v) (a+b+1)).length+c) := by
    intro u v a b hgg
    have h := correctedE_cut91 hf hs hδ N (N-1) (by omega) gS gD hSS hDD u v a b hgg
    exact (by
      dsimp [E]
      rw [show correctedE91 f gS gD (a::(u++b::v))-thirdE91 f [0] -
        (correctedE91 f gS gD ((a+b+1)::(u++v))-thirdE91 f [0]) =
        correctedE91 f gS gD (a::(u++b::v))-correctedE91 f gS gD ((a+b+1)::(u++v)) by ring]
      exact h.trans_eq (by dsimp [B,c];ring))
  have hR' : ((node [] (l++r) 0).length:ℝ)=R := by dsimp [R]; simp [node_len] <;> ring
  rw [node_grade] at hg
  cases a with
  | zero =>
    cases b with
    | zero =>
      rw [jump_zero,jump_zero,zero_add,jump_correctedF91 hf hs,zero_sub,abs_neg]
      have hg' : grade (parent l r 0)=N := by rw [←hg]; exact (node_grade l r 1)
      rw [hg']
      apply hmul
      have hgrade : grade (0::(l++r))=N-1 := by simp only [grade,List.length_cons,List.sum_cons,List.length_append,List.sum_append] at hg ⊢; omega
      have h0 := anchorE (0::(l++r)) (by simp) hgrade
      have hl : ((0::(l++r)).length:ℝ)=R := by dsimp [R]; simp [node_len] <;> ring
      rw [hl] at h0
      exact h0.trans (by nlinarith only [mul_nonneg hB (by linarith only [hR,hc] : 0≤4*(R:ℝ)+2+2*c)])
    | succ b =>
      rw [jump_zero,zero_add,jump_correctedF91 hf hs,jump_correctedF91 hf hs]
      have hge : grade (parent (l++[0]) r b)=N := by
        change grade (node (l++[0]) r (b+1))=N
        rw [show node (l++[0]) r (b+1)=pair l r 0 (b+1) by simp [node,pair],pair_grade,node_grade]
        exact hg
      have hge' : grade (parent l r (0+(b+1)))=N := by rw [←hg]; exact node_grade _ _ _
      rw [hge,hge',←mul_sub]
      apply hmul
      have hgr : grade (node [] (l++r) (b+0+1))=N-1 := by
        rw [node_grade]
        simp only [grade,List.length_append,List.sum_append,List.length_nil,List.sum_nil] at hg ⊢
        omega
      have hc' := cutE l r b 0 hgr
      rw [show (l++[0])++r=l++0::r by simp]
      simp only [Nat.zero_add,Nat.add_zero] at hc' ⊢
      have he : (node [] (l++r) (b+1)).length=R := by dsimp [R]; simp [node_len] <;> omega
      rw [he] at hc'
      exact hc'.trans (by nlinarith only [mul_nonneg hB (by positivity : 0≤(R:ℝ)^2+R+2+c*R)])
  | succ a =>
    cases b with
    | zero =>
      rw [jump_zero,add_zero,jump_correctedF91 hf hs,jump_correctedF91 hf hs]
      have hge : grade (parent l (0::r) a)=N := by
        change grade (pair l r (a+1) 0)=N
        rw [pair_grade,node_grade]
        exact hg
      have hge' : grade (parent l r ((a+1)+0))=N := by rw [←hg]; exact node_grade _ _ _
      rw [hge,hge',←mul_sub]
      apply hmul
      have hgr : grade (node [] (l++r) (a+0+1))=N-1 := by
        rw [node_grade]
        simp only [grade,List.length_append,List.sum_append,List.length_nil,List.sum_nil] at hg ⊢
        omega
      have hc' := cutE l r a 0 hgr
      have he : (node [] (l++r) (a+0+1)).length=R := by dsimp [R]; simp [node_len] <;> omega
      rw [he] at hc'
      exact hc'.trans (by nlinarith only [mul_nonneg hB (by positivity : 0≤(R:ℝ)^2+R+2+c*R)])
    | succ b =>
      rw [jump_correctedF91 hf hs,jump_correctedF91 hf hs,jump_correctedF91 hf hs]
      have hg1 : grade (parent l ((b+1)::r) a)=N := by
        change grade (pair l r (a+1) (b+1))=N
        rw [pair_grade,node_grade]; exact hg
      have hg2 : grade (parent (l++[a+1]) r b)=N := by
        change grade (node (l++[a+1]) r (b+1))=N
        rw [show node (l++[a+1]) r (b+1)=pair l r (a+1) (b+1) by simp [node,pair],pair_grade,node_grade]; exact hg
      have hg3 : grade (parent l r ((a+1)+(b+1)))=N := by rw [←hg]; exact node_grade _ _ _
      rw [hg1,hg2,hg3,←mul_add,←mul_sub]
      apply hmul
      have hgr : grade (node [] (l++r) (a+(b+1)+1))=N-1 := by
        rw [node_grade]
        simp only [grade,List.length_append,List.sum_append,List.length_nil,List.sum_nil] at hg ⊢
        omega
      have hc' := cutE l r a (b+1) hgr
      have hgr' : grade (b::((l++[a+1])++r))=N-1 := by
        simp only [node_grade,grade,List.length_cons,List.length_append,List.sum_append,List.sum_cons,List.length_nil,List.sum_nil] at hg ⊢
        omega
      have hb := anchorE (b::((l++[a+1])++r)) (by simp) hgr'
      have hl : ((b::((l++[a+1])++r)).length:ℝ)=(R:ℝ)+1 := by dsimp [R]; simp [node_len] <;> ring
      rw [hl] at hb
      have he : (node [] (l++r) (a+(b+1)+1)).length=R := by dsimp [R]; simp [node_len] <;> omega
      rw [he] at hc'
      have hc'' : |E (a::(l++(b+1)::r))-E (((a+1)+(b+1))::(l++r))|≤B*(2*R+c) := by
        simpa only [show a+(b+1)+1=(a+1)+(b+1) by omega] using hc'
      change |E (a::(l++(b+1)::r))+E (b::((l++[a+1])++r))-E (((a+1)+(b+1))::(l++r))|≤_
      rw [show E (a::(l++(b+1)::r))+E (b::((l++[a+1])++r))-E (((a+1)+(b+1))::(l++r)) =
        (E (a::(l++(b+1)::r))-E (((a+1)+(b+1))::(l++r)))+E (b::((l++[a+1])++r)) by ring]
      exact ((abs_add_le _ _).trans (add_le_add hc'' hb)).trans (by nlinarith only [hB])

#print axioms third_triple_force91
end EHReflect.Moments
