import EHReflect.K91SharpSecond
import EHReflect.K91GradeRestrict
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

theorem depthMean_log (n : ℕ) : depthMean n≤Real.log ((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [depthMean]
  | succ n ih =>
    rw [depthMean,Nat.cast_succ]
    have t : 0< (n:ℝ)+1 := by positivity
    have u : 0< (n:ℝ)+2 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos t u)
    rw [Real.log_div t.ne' u.ne'] at h
    have he : ((n:ℝ)+1)/((n:ℝ)+2)-1 = -(1/((n:ℝ)+2)) := by field_simp; ring
    rw [he] at h
    convert (show depthMean n + 1/((n:ℝ)+2)≤Real.log ((n:ℝ)+2) by linarith only [ih,h]) using 1 <;> ring

theorem sharpSigma_log {a b N : ℕ} (hN : 1≤N) (hab : a+b+1≤N) :
    sharpSigma a b≤1/3+4*Real.log (N:ℝ) := by
  have hlog : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have ha : depthMean a≤Real.log (N:ℝ) :=
    (depthMean_log a).trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a+1≤N)))
  have hb : depthMean b≤Real.log (N:ℝ) :=
    (depthMean_log b).trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : b+1≤N)))
  have ha' : depthMean (a-1)≤Real.log (N:ℝ) :=
    (depthMean_log (a-1)).trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a-1+1≤N)))
  have hb' : depthMean (b-1)≤Real.log (N:ℝ) :=
    (depthMean_log (b-1)).trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : b-1+1≤N)))
  unfold sharpSigma
  split_ifs <;> linarith only [hlog,ha,hb,ha',hb']

theorem sharp_second_span {F : Word→ℝ} {G N : ℕ} {B : ℝ} (hB : 0≤B) (hGN : G≤N)
    (h : ∀ l r p, grade (node l r p)=G → |jump F l r p|≤B*((node l r p).length-1:ℕ))
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1))=G) :
    |span F l r a b|≤ B*(2*(node l r (a+b+1)).length+1/3+4*Real.log (N:ℝ)) := by
  have hjump : ∀ l r a b, grade (node l r (a+b+1))≤G →
      |jump (fixedGrade91 F G) l (b::r) a + jump (fixedGrade91 F G) (l++[a]) r b -
        jump (fixedGrade91 F G) l r (a+b+1)| ≤
        B*(sharpJumpCount a b*(node l r (a+b+1)).length-1) := by
    intro l r a b hg'
    rw [fixedGrade_triple91]
    let k := (node l r (a+b+1)).length
    have hk : 0<k := by simp [k,node_len]
    have hk' : (1:ℝ)≤k := by exact_mod_cast hk
    by_cases heq : grade (node l r (a+b+1))=G
    · rw [if_pos heq]
      have he : node (l++[a]) r b=pair l r a b := by simp [node,pair]
      have h1 := h l (b::r) a (by change grade (pair l r a b)=G; rw [pair_grade]; exact heq)
      have h2 := h (l++[a]) r b (by rw [he,pair_grade]; exact heq)
      have h3 := h l r (a+b+1) heq
      rw [show node l (b::r) a=pair l r a b by rfl,pair_len,Nat.add_sub_cancel] at h1
      rw [he,pair_len,Nat.add_sub_cancel] at h2
      have hlen : ((node l r (a+b+1)).length:ℝ)=((node l r (a+b+1)).length-1:ℕ)+1 := by exact_mod_cast (by omega : k=(k-1)+1)
      rw [show (((node l r (a+b+1)).length - 1 : ℕ):ℝ)=(k:ℝ)-1 by change ((k-1:ℕ):ℝ)=_; change (k:ℝ)=((k-1:ℕ):ℝ)+1 at hlen; linarith only [hlen]] at h3
      change |jump F l (b::r) a|≤B*k at h1
      change |jump F (l++[a]) r b|≤B*k at h2
      change |jump F l r (a+b+1)|≤B*((k:ℝ)-1) at h3
      change _≤B*(sharpJumpCount a b*k-1)
      cases a <;> cases b <;> simp only [sharpJumpCount,Nat.succ_ne_zero,if_false,if_true,jump_zero,zero_add,add_zero] at h3 ⊢
      · simpa only [zero_sub,abs_neg,one_mul,Nat.zero_add,Nat.add_zero] using h3
      · exact (abs_sub _ _).trans (by linarith only [h2,h3])
      · exact (abs_sub _ _).trans (by linarith only [h1,h3])
      · exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith only [h1,h2,h3])
    · rw [if_neg heq,abs_zero]
      apply mul_nonneg hB
      change 0≤sharpJumpCount a b*k-1
      unfold sharpJumpCount
      split_ifs <;> linarith only [hk']
  have hv := compare_third_potential (V:=sharpSecondPrice B)
    (J:=fun r a b=>B*(sharpJumpCount a b*r-1)) hjump (sharpSecondPrice_step B hB) l r a b hg.le
  rw [fixedGrade_span91,if_pos hg] at hv
  refine hv.trans ?_
  unfold sharpSecondPrice
  apply mul_le_mul_of_nonneg_left _ hB
  have hsize : a+b+1≤N := by rw [node_grade] at hg; omega
  have hsig := sharpSigma_log (show 1≤N by omega) hsize
  have htau := mul_le_mul_of_nonneg_right (sharpTau_upper a b)
    (Nat.cast_nonneg (α:=ℝ) (node l r (a+b+1)).length)
  linarith only [hsig,htau]

#print axioms sharp_second_span
end EHReflect.Moments.Coupled
