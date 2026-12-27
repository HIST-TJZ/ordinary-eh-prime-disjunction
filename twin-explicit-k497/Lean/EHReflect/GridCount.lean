import EHReflect.CoupleConclusion

/-! All count vectors of a specified total. Zero entries are allowed, including at the endpoints of the recursion. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments

def counts : ℕ → ℕ → Finset Word
  | 0, D => if D = 0 then {[]} else ∅
  | n+1, D => (range (D+1)).biUnion fun i =>
      (counts n (D-i)).image (List.cons i)

theorem mem {n D : ℕ} {w : Word} :
    w ∈ counts n D ↔ w.length = n ∧ w.sum = D := by
  induction n generalizing w D with
  | zero =>
    cases w <;> by_cases h : D = 0 <;> simp [counts,h,eq_comm]
  | succ n ih =>
    rw [counts,mem_biUnion]
    constructor
    · rintro ⟨j,hj,hw⟩
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      rw [ih] at hv
      have := mem_range.mp hj
      rw [List.length_cons,List.sum_cons]
      omega
    · rintro ⟨hl,hs⟩
      cases w with
      | nil => simp at hl
      | cons x v =>
        rw [List.length_cons] at hl
        rw [List.sum_cons] at hs
        refine ⟨x,mem_range.mpr (by omega),mem_image.mpr ⟨v,ih.mpr ?_,rfl⟩⟩
        omega

theorem sum_counts (n D : ℕ) (f : Word → ℝ) :
    (∑ w ∈ counts (n+1) D, f w) =
      ∑ x ∈ range (D+1), ∑ w ∈ counts n (D-x), f (x::w) := by
  rw [counts,sum_biUnion]
  · apply sum_congr rfl
    intro x _
    exact sum_image (fun u _ v _ h => (List.cons.inj h).2)
  · intro x _ y _ hxy
    apply disjoint_left.mpr
    intro w h₁ h₂
    obtain ⟨v,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨z,_,he⟩ := mem_image.mp h₂
    exact hxy (List.cons.inj he).1.symm

def flip : Word → Word
  | x::y::w => y::x::w
  | w => w

theorem flip_invol : Function.Involutive flip := by
  rintro (_|⟨x,(_|⟨y,w⟩)⟩) <;> rfl

theorem flip_perm (w : Word) : (flip w).Perm w := by
  rcases w with (_|⟨x,(_|⟨y,w⟩)⟩)
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _

theorem flip_sum (n D : ℕ) (f : Word → ℝ) :
    (∑ w ∈ counts n D, f (flip w)) = ∑ w ∈ counts n D, f w := by
  have hf : ∀ w ∈ counts n D, flip w ∈ counts n D := by
    intro w hw
    rw [mem,(flip_perm w).length_eq,(flip_perm w).sum_eq]
    exact mem.mp hw
  exact sum_bij' (fun w _ => flip w) (fun w _ => flip w) hf hf
    (fun w _ => flip_invol w) (fun w _ => flip_invol w) (fun _ _ => rfl)

#print axioms mem
#print axioms sum_counts
#print axioms flip_invol
#print axioms flip_perm
#print axioms flip_sum
end EHReflect.Grid
