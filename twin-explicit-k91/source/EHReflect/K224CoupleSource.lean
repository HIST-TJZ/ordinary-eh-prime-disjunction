import EHReflect.K224CoupleTelescope
import EHReflect.K224MomentCanonical
import K497Moment
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Set Filter Finset Coupled

theorem jump_center {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) (l r : Word) (n : ℕ) :
    jump (centerF f) l r (n+1)=((grade (parent l r n):ℝ)-1)*centerE f (n::(l++r)) := by
  rw [jump_succ,centerF_source hf hs,coeff,← mul_assoc,mul_div_cancel₀]
  positivity

theorem centered_bound {f : Parts→ℝ} (hf : AllTests f) {h C B : ℝ}
    (hh : 0≤h) (hh' : h<1) (hB : 0≤B) (hC : 0≤C)
    (hd : HeadPointwise (error f) h C B) (N : ℕ) :
    Bounded (centerE f) N ((N:ℝ)*(C+B*(N:ℝ)*h)) 0 := by
  have h0 := weighted_first hf.error_all hh hh' hB hC hd N
  intro l r p hg
  cases p with
  | zero => simp [jump_zero]; positivity
  | succ n =>
    rw [jump_succ,centerE_split,← jump_succ]
    exact h0 l r (n+1) hg

theorem centerE_anchor_all (f : Parts→ℝ) : Anchor (centerE f) := by
  intro n
  unfold centerE
  rw [anchor (error f) n]

theorem centerE_move {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (a b : ℕ) (l r : Word) :
    centerE f (a::(l++b::r))=centerE f (a::b::(l++r)) := by
  apply centerE_perm hf hs
  exact List.perm_middle

theorem centerE_cut {f : Parts→ℝ} {N : ℕ} {A : ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (h : Bounded (centerE f) N A 0) (hA : 0≤A)
    (l r : Word) (a b : ℕ) (hg : grade (node [] (l++r) (a+b+1))≤N) :
    |centerE f (a::(l++b::r))-centerE f ((a+b+1)::(l++r))|≤3*A := by
  rw [centerE_move hf hs]
  have hu := compare h le_rfl [] (l++r) a b hg
  rw [span,abs_sub_comm] at hu
  simpa [node,pair,price] using hu

theorem centerE_abs {f : Parts→ℝ} {A : ℝ} {N : ℕ}
    (h : Bounded (centerE f) N A 0) (hA : 0≤A)
    (w : Word) (hl : 0<w.length) (hg : grade w≤N) :
    |centerE f w|≤(w.length-1:ℕ)*(3*A) := by
  have he := first_tight (centerE_anchor_all f) h hA w hl hg
  rwa [centerE_anchor,sub_zero] at he

#print axioms jump_center
#print axioms centered_bound
#print axioms centerE_move
#print axioms centerE_cut
#print axioms centerE_abs
end EHReflect.Moments.K497
