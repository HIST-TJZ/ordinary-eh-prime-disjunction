import EHReflect.K91ThirdMoments
import EHReflect.K91SharpFirst
import EHReflect.K224CoupleTelescope
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

theorem word_grade_ge_length (w : Word) : w.length≤grade w := by unfold grade; omega

theorem boundS91 {f : Parts→ℝ} (hf : AllTests f) {δ : ℝ} (hδ : 0≤δ) (N : ℕ)
    (hS : ∀ (k i : ℕ), i≤k → k+1≤N → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ) :
    Bounded (thirdS91 f) N ((N:ℝ)*δ) 0 := by
  intro l r p hg
  rw [zero_mul,add_zero]
  cases p with
  | zero => rw [jump_zero,abs_zero]; positivity
  | succ n =>
    rw [jump_succ]
    have hr : l.length+r.length+1≤N := by
      have hh := word_grade_ge_length (node l r (n+1))
      rw [node_len] at hh
      omega
    exact scale hg (gap_bound_marked hf.error_all.error_all hδ l r n
      (hS _ _ (by omega) hr)) hδ

theorem boundD91 {f : Parts→ℝ} (hf : AllTests f) {δ : ℝ} (hδ : 0≤δ) (N a : ℕ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤N+(a+1) →
      ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ) :
    Bounded (fun w=>thirdD91 f (a::w)) N ((N+a+1:ℕ)*δ) 0 := by
  intro l r p hg
  rw [zero_mul,add_zero]
  cases p with
  | zero => rw [jump_zero,abs_zero]; positivity
  | succ n =>
    have hsame : jump (fun w=>thirdD91 f (a::w)) l r (n+1)=
      jump (thirdD91 f) (a::l) r (n+1) := rfl
    rw [hsame,jump_succ]
    have he : grade (parent (a::l) r n) = grade (node l r (n+1))+a+1 := by
      unfold parent node grade
      simp only [List.cons_append,List.length_cons,List.length_append,List.sum_cons,List.sum_append]
      omega
    have hg' : grade (parent (a::l) r n)≤N+a+1 := by omega
    have hh := word_grade_ge_length (parent (a::l) r n)
    have hlen : (parent (a::l) r n).length = l.length+r.length+2 := by simp [parent]; omega
    rw [hlen] at hh
    have hr : (a::l).length+r.length+1≤N+(a+1) := by simp only [List.length_cons]; omega
    exact scale hg' (gap_bound_marked hf.error_all.side_all91 hδ (a::l) r n
      (hD _ _ (by simp) (by omega) hr)) hδ

theorem same_anchor91 {f : Parts→ℝ} (hf : AllTests f) {δ : ℝ} (hδ : 0≤δ) (N : ℕ)
    (hS : ∀ (k i : ℕ), i≤k → k+1≤N → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (w : Word) (hw : 0<w.length) (hg : grade w≤N) :
    |thirdS91 f w-thirdS91 f [0]| ≤ 2*(N:ℝ)*δ*(w.length-1:ℕ) := by
  have h := telescope_tight (anchor (error (error f))) (T:=2*((N:ℝ)*δ)) (by positivity)
    (N:=N) (fun z a b hg => sharp_first_span (by positivity) (boundS91 hf hδ N hS) [] z a b hg)
    w hw hg
  exact h.trans_eq (by ring)

theorem distinct_span_fixed91 {f : Parts→ℝ} (hf : AllTests f) {δ : ℝ} (hδ : 0≤δ) (N a : ℕ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤N+(a+1) →
      ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
    (l r : Word) (b c : ℕ) (hg : grade (node l r (b+c+1))≤N) :
    |thirdD91 f (a::node l r (b+c+1))-thirdD91 f (a::pair l r b c)|≤2*(N+a+1:ℕ)*δ := by
  have h := sharp_first_span (F:=fun w=>thirdD91 f (a::w)) (by positivity) (boundD91 hf hδ N a hD) l r b c hg
  exact h.trans_eq (by ring)

#print axioms same_anchor91
#print axioms distinct_span_fixed91
end EHReflect.Moments
