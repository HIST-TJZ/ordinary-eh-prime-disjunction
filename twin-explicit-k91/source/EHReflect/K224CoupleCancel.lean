import EHReflect.K224CoupleSource
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Set Filter Finset Coupled

theorem center_triple {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {N : ℕ} {A : ℝ} (he : Bounded (centerE f) N A 0) (hA : 0≤A)
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1))≤N) :
    |jump (centerF f) l (b::r) a + jump (centerF f) (l++[a]) r b -
       jump (centerF f) l r (a+b+1)| ≤
      3*(N:ℝ)*A*((node l r (a+b+1)).length+1) := by
  let g := grade (node l r (a+b+1))
  let R := (node l r (a+b+1)).length
  have hgpos : 0<g := by simp [g,node_grade]
  have hgN : (g:ℝ)-1≤N := by exact (sub_le_self _ zero_le_one).trans (by exact_mod_cast hg)
  have hg0 : 0≤(g:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast hgpos)
  have hR : 0<R := by simp [R,node_len]
  have hbnd : (g:ℝ)-1≥0 := hg0
  have hmul : ∀ x : ℝ, |x|≤3*A*(R+1) → |((g:ℝ)-1)*x|≤3*(N:ℝ)*A*(R+1) := by
    intro x hx
    rw [abs_mul,abs_of_nonneg hg0]
    calc
      _ ≤ ((g:ℝ)-1)*(3*A*(R+1)) := mul_le_mul_of_nonneg_left hx hg0
      _ ≤ (N:ℝ)*(3*A*(R+1)) := mul_le_mul_of_nonneg_right hgN (by positivity)
      _ = _ := by ring
  rw [node_grade] at hg
  cases a with
  | zero =>
    cases b with
    | zero =>
      rw [jump_zero,jump_zero,zero_add,jump_center hf hs,zero_sub,abs_neg]
      change |((g:ℝ)-1)* centerE f (0::(l++r))|≤_
      apply hmul
      have hgrade : grade (0::(l++r))≤N := by
        simp only [g,node_grade,grade,List.length_cons,List.sum_cons,List.length_append,List.sum_append] at hg ⊢
        omega
      have h0 := centerE_abs he hA (0::(l++r)) (by simp) hgrade
      refine h0.trans ?_
      have hlen : ((0::(l++r)).length-1:ℕ)≤R+1 := by simp [R,node_len]; omega
      have hlr : (((0::(l++r)).length-1:ℕ):ℝ)≤(R:ℝ)+1 := by exact_mod_cast hlen
      nlinarith only [mul_le_mul_of_nonneg_right hlr (show 0≤3*A by positivity)]
    | succ b =>
      rw [jump_zero,zero_add,jump_center hf hs,jump_center hf hs]
      have hge : grade (parent (l++[0]) r b)=g := by
        change grade (node (l++[0]) r (b+1))=_
        rw [show node (l++[0]) r (b+1)=pair l r 0 (b+1) by simp [node,pair],pair_grade]
      have hge' : grade (parent l r (0+(b+1)))=g := rfl
      rw [hge,hge',← mul_sub]
      apply hmul
      have hgr : grade (node [] (l++r) (b+0+1))≤N := by
        rw [node_grade]
        simp only [grade,List.length_append,List.sum_append,List.length_nil,List.sum_nil] at hg ⊢
        omega
      have hc := centerE_cut hf hs he hA (l) r b 0 hgr
      rw [show (l++[0])++r=l++0::r by simp]
      simp only [Nat.zero_add,Nat.add_zero] at hc ⊢
      refine hc.trans ?_
      have hR0 : (0:ℝ)≤R := by positivity
      nlinarith only [mul_nonneg hA hR0]
  | succ a =>
    cases b with
    | zero =>
      rw [jump_zero,add_zero,jump_center hf hs,jump_center hf hs]
      have hge : grade (parent l (0::r) a)=g := by
        change grade (pair l r (a+1) 0)=_
        rw [pair_grade]
      have hge' : grade (parent l r ((a+1)+0))=g := rfl
      rw [hge,hge',← mul_sub]
      apply hmul
      have hgr : grade (node [] (l++r) (a+0+1))≤N := by
        rw [node_grade]
        simp only [grade,List.length_append,List.sum_append,List.length_nil,List.sum_nil] at hg ⊢
        omega
      have hc := centerE_cut hf hs he hA l r a 0 hgr
      refine hc.trans ?_
      nlinarith only [mul_nonneg hA (show (0:ℝ)≤R by positivity)]
    | succ b =>
      rw [jump_center hf hs,jump_center hf hs,jump_center hf hs]
      have hg1 : grade (parent l ((b+1)::r) a)=g := by
        change grade (pair l r (a+1) (b+1))=_
        rw [pair_grade]
      have hg2 : grade (parent (l++[a+1]) r b)=g := by
        change grade (node (l++[a+1]) r (b+1))=_
        rw [show node (l++[a+1]) r (b+1)=pair l r (a+1) (b+1) by simp [node,pair],pair_grade]
      have hg3 : grade (parent l r ((a+1)+(b+1)))=g := rfl
      rw [hg1,hg2,hg3,← mul_add,← mul_sub]
      apply hmul
      have hgr : grade (node [] (l++r) (a+(b+1)+1))≤N := by
        rw [node_grade]
        simp only [grade,List.length_append,List.sum_append,List.length_nil,List.sum_nil] at hg ⊢
        omega
      have hc := centerE_cut hf hs he hA l r a (b+1) hgr
      have hgr' : grade (b::((l++[a+1])++r))≤N := by
        simp only [node_grade,grade,List.length_cons,List.length_append,List.sum_append,List.sum_cons,List.length_nil,List.sum_nil] at hg ⊢
        omega
      have hb := centerE_abs he hA (b::((l++[a+1])++r)) (by simp) hgr'
      have hl : ((b::((l++[a+1])++r)).length-1:ℕ)=R := by simp [R,node_len]; omega
      rw [hl] at hb
      have hc' : |centerE f (a::(l++(b+1)::r))-centerE f (((a+1)+(b+1))::(l++r))|≤3*A := by
        simpa [show a+(b+1)+1=(a+1)+(b+1) by omega] using hc
      have ht := abs_add_le (centerE f (a::(l++(b+1)::r))-centerE f (((a+1)+(b+1))::(l++r))) (centerE f (b::((l++[a+1])++r)))
      have hsum := (ht.trans (add_le_add hc' hb))
      rw [show centerE f (a::(l++(b+1)::r)) - centerE f (((a+1)+(b+1))::(l++r)) + centerE f (b::((l++[a+1])++r)) =
        centerE f (a::(l++(b+1)::r)) + centerE f (b::((l++[a+1])++r)) - centerE f (((a+1)+(b+1))::(l++r)) by ring] at hsum
      exact hsum.trans_eq (by ring)

#print axioms center_triple
end EHReflect.Moments.K497
