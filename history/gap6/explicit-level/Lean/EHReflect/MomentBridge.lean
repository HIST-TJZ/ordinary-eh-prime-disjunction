import EHReflect.Face

/-!
Exact source removal for normalized moments on all simplices of bounded grade.
The marked coordinate of E is always stored first. The other coordinates
are kept in order. No symmetry of E between the marked and unmarked slots
is assumed.
-/
noncomputable section
namespace EHReflect.Moments
open Finset

def unitWord (n i : ℕ) : Word := parent (zeros i) (zeros (n-i)) 0

/-- The simplex identity ∑ tᵢ = 1 applied to the constant monomial. -/
def SimplexMass (F : Word → ℝ) (N : ℕ) : Prop :=
  ∀ n, n+2 ≤ N → F (zeros (n+1)) = av n (fun i => F (unitWord n i))

theorem zeros_add (a b : ℕ) : zeros a ++ zeros b = zeros (a+b) := by
  unfold zeros
  rw [List.replicate_add]

theorem parent_children_zero (n i : ℕ) (hi : i ∈ range (n+1)) :
    child (zeros i) (zeros (n-i)) 0 0 = zeros (n+2) := by
  have hle := mem_range.mp hi
  have h : 0::0::zeros (n-i) = zeros (n-i+2) := by
    rw [zeros,zeros,List.replicate_succ,List.replicate_succ]
  change zeros i ++ (0::0::zeros (n-i)) = _
  rw [h,zeros_add]
  congr 1
  omega

theorem unit_grade (n i : ℕ) (hi : i ∈ range (n+1)) :
    grade (unitWord n i) = n+2 := by
  have h := (child_stats (zeros i) (zeros (n-i)) 0 0 (by simp)).2.2
  rw [parent_children_zero n i hi] at h
  simpa [unitWord,zeros,grade,List.sum_replicate,parent] using h.symm

theorem unit_split (F : Word → ℝ) (n i : ℕ) (hi : i ∈ range (n+1)) :
    splitGap F (zeros i) (zeros (n-i)) 0 = F (zeros (n+2)) - F (unitWord n i) := by
  simp [splitGap,av,unitWord,parent_children_zero n i hi]

theorem controlled_of_splits {F : Word → ℝ} {N : ℕ} {ε : ℝ}
    (mass : SimplexMass F N)
    (splits : ∀ l r n, grade (parent l r n) ≤ N → |splitGap F l r n| ≤ ε) :
    Controlled F N ε where
  split := splits
  mass := by
    rintro (_|n) hr hg
    · omega
    rw [massGap,mass n hg,abs_sub_comm]
    apply av_close
    intro i hi
    have h := splits (zeros i) (zeros (n-i)) 0 ((unit_grade n i hi).le.trans hg)
    rw [unit_split F n i hi,abs_sub_comm] at h
    exact h

theorem reduced_stats (l r : Word) (n : ℕ) :
    0 < (n :: (l++r)).length ∧ grade (n :: (l++r)) + 1 = grade (parent l r n) := by
  simp only [grade,parent,List.length_cons,List.length_append,List.sum_cons,List.sum_append]
  omega

/-- This is the exact merge relation, with the marked entry moved to position zero. -/
def Source (G E : Word → ℝ) (N : ℕ) : Prop :=
  ∀ l r n, grade (parent l r n) ≤ N →
    splitGap G l r n = coeff l r n * E (n :: (l++r))

theorem corrected_simplex {G : Word → ℝ} {N : ℕ} (mass : SimplexMass G N) (c : ℝ) :
    SimplexMass (corrected G c) N := by
  intro n hg
  have hface : ∀ i ∈ range (n+1), face (unitWord n i) = face (zeros (n+1)) := by
    intro i hi
    have hle := mem_range.mp hi
    have hcount : (unitWord n i).count 0 = n := by
      simp [unitWord,parent,zeros,List.count_cons]
      omega
    rw [face,unit_grade n i hi,hcount,zeros_face]
    push_cast
    ring
  unfold corrected
  rw [mass n hg,av_sub,av_mul]
  have hconst : av n (fun i => face (unitWord n i)) = face (zeros (n+1)) := by
    unfold av
    rw [sum_congr rfl hface]
    exact av_const n _
  rw [hconst]

theorem corrected_control {G E : Word → ℝ} {N : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (mass : SimplexMass G N) (g : Source G E N) (e : Controlled E N ε) :
    Controlled (corrected G (E [0])) N (2*(N:ℝ)^2*ε) := by
  apply controlled_of_splits (corrected_simplex mass _)
  intro l r n hg
  have hs := reduced_stats l r n
  have he := uniform_stability hε e (n :: (l++r)) hs.1 (by omega)
  obtain ⟨h0,hN⟩ := coeff_bounds l r n N hg
  rw [corrected_split,g l r n hg,mul_comm (E [0]),← mul_sub,abs_mul,abs_of_nonneg h0]
  have h' := mul_le_mul hN he (abs_nonneg _) (Nat.cast_nonneg _)
  apply h'.trans
  exact le_of_eq (by ring)

theorem interior_stability {G E : Word → ℝ} {N : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (mass : SimplexMass G N) (g : Source G E N) (e : Controlled E N ε)
    (w : Word) (hlen : 0 < w.length) (hg : grade w ≤ N) (hw : 0 ∉ w) :
    |G w - G [0]| ≤ 4*(N:ℝ)^3*ε := by
  have h := uniform_stability (by positivity) (corrected_control hε mass g e) w hlen hg
  have hf : face w = 0 := by simp [face,List.count_eq_zero_of_not_mem hw]
  have h0 : face [0] = 0 := by simp [face,grade]
  unfold corrected at h
  simp only [hf,h0,mul_zero,sub_zero] at h
  apply h.trans
  exact le_of_eq (by ring)

#print axioms controlled_of_splits
#print axioms interior_stability
end EHReflect.Moments
