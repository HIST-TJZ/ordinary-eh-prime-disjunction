import EHReflect.Moments

/-!
The boundary correction is the sum of the codimension-one face measures, in
normalized monomial coordinates. Its split defect is exactly the constant-source term.
-/
noncomputable section
namespace EHReflect.Moments
open Finset

def face (w : Word) : ℝ := ((grade w:ℝ)-1) * (w.count 0 : ℝ)/2

def coeff (l r : Word) (n : ℕ) : ℝ :=
  ((grade (parent l r n):ℝ)-1)/((n:ℝ)+1)

theorem face_per_child (l r : Word) (n i : ℕ) (hi : i ∈ range (n+1)) :
    face (child l r n i) = face (parent l r n) +
      ((grade (parent l r n) : ℝ)-1)/2 *
        ((if i = 0 then (1:ℝ) else 0) + (if i = n then 1 else 0)) := by
  have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hx : n-i = 0 ↔ i = n := by omega
  have he : (child l r n i).count 0 = (parent l r n).count 0 +
      ((if i = 0 then 1 else 0) + (if i = n then 1 else 0)) := by
    simp only [child,parent,List.count_append,List.count_cons,beq_iff_eq,hx,Nat.succ_ne_zero,if_false]
    split_ifs <;> omega
  unfold face
  rw [(child_stats l r n i hi).2.2,he]
  push_cast
  ring

theorem splitGap_face (l r : Word) (n : ℕ) :
    splitGap face l r n = coeff l r n := by
  unfold splitGap av
  rw [sum_congr rfl (fun i (hi : i ∈ range (n+1)) => face_per_child l r n i hi),
    sum_add_distrib, sum_const, ← mul_sum, sum_add_distrib]
  simp only [sum_ite_eq', mem_range, Nat.zero_lt_succ, Nat.lt_succ_self, if_true,card_range,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold coeff
  field_simp
  ring

theorem zeros_face (r : ℕ) : face (zeros r) = ((r:ℝ)-1)*r/2 := by
  simp [zeros,face,grade,List.sum_replicate]

theorem massGap_face (r : ℕ) : massGap face r = r := by
  rw [massGap, zeros_face, zeros_face,Nat.cast_succ]
  ring

theorem coeff_bounds (l r : Word) (n N : ℕ) (h : grade (parent l r n) ≤ N) :
    0 ≤ coeff l r n ∧ coeff l r n ≤ N := by
  have hlen : 1 ≤ grade (parent l r n) := by
    simp only [grade,parent,List.length_append,List.length_cons]
    omega
  have h₁ : 1 ≤ (grade (parent l r n):ℝ) := by exact_mod_cast hlen
  have h₂ : (grade (parent l r n):ℝ) ≤ N := by exact_mod_cast h
  unfold coeff
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · exact (div_le_iff₀ (by positivity)).mpr (by
      have hmul : 0 ≤ (N:ℝ)*n := by positivity
      linarith)

def corrected (G : Word → ℝ) (c : ℝ) : Word → ℝ := fun w => G w - c * face w

theorem corrected_mass (G : Word → ℝ) (c : ℝ) (r : ℕ) :
    massGap (corrected G c) r = massGap G r - c*r := by
  have h := massGap_face r
  unfold massGap at *
  unfold corrected
  rw [← h]
  ring

theorem corrected_split (G : Word → ℝ) (c : ℝ) (l r : Word) (n : ℕ) :
    splitGap (corrected G c) l r n = splitGap G l r n - c*coeff l r n := by
  rw [← splitGap_face]
  unfold splitGap corrected
  rw [av_sub,av_mul]
  ring

#print axioms splitGap_face
#print axioms massGap_face
end EHReflect.Moments
