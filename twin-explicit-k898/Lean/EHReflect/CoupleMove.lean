import EHReflect.CoupleStep

/-! Merge adjacent entries until the single-slot moment, preserving the grade at each merge. -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset MeasureTheory

variable {A B T : ℝ} {N R : ℕ} {F : Word → ℝ}

def Anchor (F : Word → ℝ) : Prop := ∀ n, F [n] = F [0]

theorem anchor (f : Parts → ℝ) : Anchor (integralMom f) := by
  intro n
  rw [value_single,integralMom,raw,show [n].length-1=0 by rfl,
    simplex_atom zero_lt_one,integral_dirac]
  have he : grade [n] - 1 = n := by simp [grade,Nat.add_comm]
  rw [weight,he,mon_cons,term]
  simp only [one_pow,mon,mul_one]
  have hp : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem correct_anchor (h : Anchor F) (c : ℝ) : Anchor (corrected F c) := by
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    have hz : face [0] = 0 := by simp [face,grade]
    have hp : face [n+1] = 0 := by simp [face,List.count_cons]
    simp only [corrected,h (n+1),hz,hp]

theorem telescope (ha : Anchor F) (hT : 0 ≤ T)
    (hs : ∀ (z : Word) (a b : ℕ), grade (node [] z (a+b+1)) ≤ N →
      (node [] z (a+b+1)).length ≤ R → |span F [] z a b| ≤ T)
    (w : Word) (hl : 0 < w.length) (hg : grade w ≤ N) (hr : w.length ≤ R) :
    |F w-F [0]| ≤ w.length*T := by
  have aux (n : ℕ) : ∀ (w : Word), w.length = n → 0 < w.length → grade w ≤ N →
      w.length ≤ R → |F w-F [0]| ≤ w.length*T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro (_|⟨a,(_|⟨b,z⟩)⟩) hn hl hg hr
      · simp at hl
      · rw [ha a,sub_self,abs_zero]
        positivity
      · let t := node [] z (a+b+1)
        have he : (a::b::z).length = t.length+1 := pair_len [] z a b
        have hgt : grade t ≤ N := by rw [← pair_grade]; exact hg
        have ht := ih t.length (by omega) t rfl (by simp [t,node]) hgt (by omega)
        have hu := hs z a b hgt (by change t.length ≤ R; omega)
        rw [span,abs_sub_comm] at hu
        refine (abs_sub_le (F (a::b::z)) (F t) (F [0])).trans ?_
        rw [he,Nat.cast_succ,add_mul,one_mul,add_comm ((t.length:ℝ)*T)]
        exact add_le_add hu ht
  exact aux _ w rfl hl hg hr

#print axioms anchor
#print axioms correct_anchor
#print axioms telescope
end EHReflect.Moments.Coupled
