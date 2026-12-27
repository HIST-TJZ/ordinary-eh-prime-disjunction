import EHReflect.K91ThirdFaceE
import EHReflect.K91ThirdPotential
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

def fixedGrade91 (F : Word→ℝ) (N : ℕ) (w : Word) := if grade w=N then F w else 0

theorem fixedGrade_piece91 (F : Word→ℝ) (N : ℕ) (l r : Word) (p j : ℕ) (hj : j<p) :
    piece (fixedGrade91 F N) l r p j = if grade (node l r p)=N then piece F l r p j else 0 := by
  have h : j+(p-1-j)+1=p := by omega
  unfold piece fixedGrade91
  rw [pair_grade,h]
  split <;> simp

theorem fixedGrade_jump91 (F : Word→ℝ) (N : ℕ) (l r : Word) (p : ℕ) :
    jump (fixedGrade91 F N) l r p = if grade (node l r p)=N then jump F l r p else 0 := by
  unfold jump
  rw [sum_congr rfl (fun j hj=>fixedGrade_piece91 F N l r p j (mem_range.mp hj))]
  split <;> simp

theorem fixedGrade_span91 (F : Word→ℝ) (N : ℕ) (l r : Word) (a b : ℕ) :
    span (fixedGrade91 F N) l r a b =
      if grade (node l r (a+b+1))=N then span F l r a b else 0 := by
  unfold span fixedGrade91
  rw [pair_grade]
  split <;> simp

theorem fixedGrade_triple91 (F : Word→ℝ) (N : ℕ) (l r : Word) (a b : ℕ) :
    jump (fixedGrade91 F N) l (b::r) a +
    jump (fixedGrade91 F N) (l++[a]) r b - jump (fixedGrade91 F N) l r (a+b+1)
      = if grade (node l r (a+b+1))=N then
        jump F l (b::r) a + jump F (l++[a]) r b - jump F l r (a+b+1) else 0 := by
  have he : node (l++[a]) r b=pair l r a b := by simp [node,pair]
  rw [fixedGrade_jump91,fixedGrade_jump91,fixedGrade_jump91,
    show node l (b::r) a=pair l r a b by rfl,he,pair_grade]
  split <;> simp

#print axioms fixedGrade_triple91
end EHReflect.Moments.Coupled
