import EHReflect.Radius47Discrete
import EHReflect.RadiusTwoScaleSlot

/-! The exceptional reciprocal cost sees precisely count-one coordinates.
Its full even-rank sum is a single row of the double-marked energy. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Moments Grid Weighted

def unitMark (i : ℝ) : ℝ := if i=1 then 1 else 0

theorem unit_flip {n D : ℕ} {f : Word → ℝ} (hf : Symm f) :
    (∑ w ∈ counts (n+2) D, unitMark (head w.tail)*f w) =
      ∑ w ∈ counts (n+2) D, unitMark (head w)*f w := by
  refine Eq.trans ?_ (flip_sum (n+2) D (fun w => unitMark (head w)*f w))
  apply sum_congr rfl
  intro w hw
  rw [hf _ _ (flip_perm w)]
  have hl := (Grid.mem.mp hw).1
  rcases w with (_|⟨x,(_|⟨y,w⟩)⟩)
  · simp at hl
  · simp at hl
  · rfl

theorem unit_all (n D : ℕ) {f : Word → ℝ} (hf : Symm f) :
    (∑ w ∈ counts n D, (w.count 1:ℝ)*f w) =
      n*(∑ w ∈ counts n D, unitMark (head w)*f w) := by
  induction n generalizing f D with
  | zero => by_cases h : D=0 <;> simp [counts,h]
  | succ n ih =>
    have h₁ : (∑ w ∈ counts (n+1) D, (w.count 1:ℝ)*f w) =
        (∑ w ∈ counts (n+1) D, unitMark (head w)*f w) +
        n*(∑ w ∈ counts (n+1) D, unitMark (head w.tail)*f w) := by
      rw [sum_counts,sum_counts,sum_counts,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have hs : Symm (fun w => f (x::w)) := fun u v hu => hf _ _ (hu.cons x)
      have ht := ih (D-x) hs
      have hcons (w : Word) : ((x::w).count 1:ℝ)=unitMark (x:ℝ)+(w.count 1:ℝ) := by
        rw [List.count_cons]
        by_cases h : x=1
        · simp [unitMark,h,Nat.cast_succ,add_comm]
        · simp [unitMark,h,show (x:ℝ) ≠ 1 by exact_mod_cast h]
      simp only [hcons,List.tail_cons,show ∀ w : Word, head (x::w)=(x:ℝ) from fun _ => rfl,
        add_mul,sum_add_distrib]
      rw [ht]
    rw [h₁,Nat.cast_succ,add_mul,one_mul,add_comm]
    cases n with
    | zero => simp
    | succ n => rw [unit_flip hf]

def unitMass (n D : ℕ) (F : ℕ → ℝ) :=
  (∑ w ∈ counts n D, (w.count 1:ℝ)*Grid.sq F w)/(n.factorial:ℝ)

theorem unit_mass_step {D n : ℕ} (hd : 1≤D) (F : ℕ → ℝ) :
    unitMass (n+1) D F = mass n (D-1) (step F 1) := by
  rw [unitMass,unit_all _ _ (sq_symm F),sum_counts]
  have h (i : ℕ) : (∑ w ∈ counts n (D-i), unitMark (head (i::w))*Grid.sq F (i::w)) =
      if i=1 then ∑ w ∈ counts n (D-1), Grid.sq (step F 1) w else 0 := by
    by_cases hi : i=1
    · subst i
      simp [unitMark,head,mark_cons]
      exact sum_congr rfl fun w _ => by simpa [head] using mark_cons F 1 w
    · simp [unitMark,head,hi,show (i:ℝ) ≠ 1 by exact_mod_cast hi]
  simp_rw [h]
  rw [sum_ite_eq',if_pos (mem_range.mpr (by omega : 1<D+1)),mass,Nat.factorial_succ,Nat.cast_mul]
  exact mul_div_mul_left _ _ (by positivity)

theorem unitMassSum {D : ℕ} (hd : 2≤D) (F : ℕ → ℝ) (r : ℕ) (B : ℝ)
    (hB : 0≤B) (h : ∀ j, j+1<D → |(D:ℝ)*step (step F 1) 1 j| ≤ B/D) :
    (D:ℝ)^2*(∑ n ∈ ranks r,unitMass (n+1) D F) ≤ B^2/D := by
  simp_rw [unit_mass_step (by omega : 1≤D)]
  have hh : (∑ n ∈ ranks r,mass n (D-1) (step F 1)) ≤ total r (D-1) (step F 1) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mass_nn _ _ _)
  have ht := (mul_le_mul_of_nonneg_left hh (sq_nonneg (D:ℝ))).trans
    (mul_le_mul_of_nonneg_left (total_bound (by omega : 0<D-1) r _) (sq_nonneg (D:ℝ)))
  refine ht.trans ?_
  rw [sqEnergy,mul_sum]
  have hd' : (0:ℝ)<D := by positivity
  refine (sum_le_sum (g:=fun _ => (B/D)^2) fun j hj => ?_).trans ?_
  · have he := pow_le_pow_left₀ (abs_nonneg _) (h j (by have := mem_range.mp hj;omega)) 2
    rw [sq_abs,mul_pow] at he
    exact he
  · rw [sum_const,card_range,nsmul_eq_mul]
    calc
      _ ≤ (D:ℝ)*(B/D)^2 := by
        gcongr
        exact_mod_cast Nat.sub_le D 1
      _ = B^2/D := by field_simp;ring

#print axioms unit_all
#print axioms unit_mass_step
#print axioms unitMassSum
end EHReflect.Resolution.Radius
