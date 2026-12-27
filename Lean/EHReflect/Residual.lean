import EHReflect.Prefix

/-! The exact factors 1!, 2!, 3! from the remaining prime orders
are the coefficients of the completed polynomial differences. -/
noncomputable section
namespace EHReflect.Arithmetic
open Finset Limit Moments

variable {Y T : ℕ} {L : ℝ}

def topUp (x : Parts) := (1-x.sum)::x

theorem slice_prime (hT : Squarefree T) (L : ℝ) (f : Parts → ℝ) (x : Parts) :
    slice 1 (fun x z => f (z.sum :: x)) x (parts L T) =
      if T.Prime then part L T * f (part L T :: x) else 0 := by
  have hh : (parts L T).length = 1 ↔ T.Prime := by
    rw [prime_parts_length,squarefree_rank_one hT]
  simp only [slice,← hh,parts_sum L hT]
  split
  · next hl =>
      have he : (parts L T).prod = part L T := by
        rw [← parts_sum L hT]
        obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hl
        rw [ha,List.prod_singleton,List.sum_singleton]
      rw [he,Nat.factorial_one,Nat.cast_one,one_mul]
  · rfl

theorem ranked_prime (hY : Squarefree Y) (hL : 0 < L) (k : ℕ) (f : Parts → ℝ) :
    ranked L (k+1) Y f = prefixSum L k Y fun x T =>
      if T.Prime then part L T * f (part L T :: x) else 0 := by
  have hh : ∀ x z : Parts, z.length = 1 → f (z ++ x) = f (z.sum :: x) := by
    intro x z hz
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hz
    simp
  rw [ranked_slice hY hL k 1 f (fun x z => f (z.sum :: x)) hh
    (fun x _ _ h => by simp only [h.sum_eq])]
  apply prefix_congr
  intro m hm l _ _
  exact slice_prime (hY.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1)) _ _ _

def collapsed (g f : Parts → ℝ) (x z : Parts) := g (z.sum :: x) * f (topUp x)

theorem ranked_lift (hY : Squarefree Y) (hL : 0 < L) (k s : ℕ) (merge : Parts → Parts)
    (hh : ∀ x z : Parts, z.length = s → merge (z ++ x) = z.sum :: x)
    (g f : Parts → ℝ) :
    ranked L (k+s) Y (Lift merge g f) =
      prefixSum L k Y fun x T => slice s (collapsed g f) x (parts L T) := by
  apply ranked_slice hY hL
  · intro x z hz
    rw [Lift,hh x z hz,anchor_cons]
    rfl
  · intro x z w h
    rw [collapsed,collapsed,h.sum_eq]

theorem merge_one (x z : Parts) (h : z.length = 1) : id (z ++ x) = z.sum :: x := by
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
  simp

theorem merge_two (x z : Parts) (h : z.length = 2) : fuse (z ++ x) = z.sum :: x := by
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp h
  simp

theorem merge_three (x z : Parts) (h : z.length = 3) :
    (fuse ∘ fuse) (z ++ x) = z.sum :: x := by
  rcases z with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩ <;> simp [add_assoc] at h ⊢

theorem slices_quad (f : Parts → ℝ) (x z : Parts) :
    slice 1 (collapsed firstVal f) x z + slice 2 (collapsed (fun _ => 1) f) x z =
      f (topUp x) * Q (complete 2 z.sum) z := by
  rw [Q_quadratic]
  rcases z with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;>
    simp [slice,collapsed,firstVal,Nat.factorial] <;> ring

theorem slices_cube (f : Parts → ℝ) (x z : Parts) :
    slice 1 (collapsed (fun t => firstVal t^2) f) x z +
    slice 2 (collapsed (fun t => 3/2*firstVal t) f) x z +
    slice 3 (collapsed (fun _ => 1) f) x z =
      f (topUp x) * Q (complete 3 z.sum) z := by
  rw [Q_cubic]
  rcases z with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩ <;>
    simp [slice,collapsed,firstVal,Nat.factorial] <;> ring

def completed (L : ℝ) (j : ℕ) (T : ℕ) := sieve L (complete j (part L T)) T

theorem ranked_quad (hY : Squarefree Y) (hL : 0 < L) (k : ℕ) (f : Parts → ℝ) :
    ranked L (k+1) Y (Lift id firstVal f) +
    ranked L (k+2) Y (Lift fuse (fun _ => 1) f) =
      prefixSum L k Y fun x T => f (topUp x) * completed L 2 T := by
  rw [ranked_lift hY hL k 1 id merge_one,ranked_lift hY hL k 2 fuse merge_two,← prefix_add]
  apply prefix_congr
  intro m hm _ _ _
  have hT := hY.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1)
  rw [slices_quad,parts_sum L hT]
  rfl

theorem ranked_cube (hY : Squarefree Y) (hL : 0 < L) (k : ℕ) (f : Parts → ℝ) :
    ranked L (k+1) Y (Lift id (fun t => firstVal t^2) f) +
    ranked L (k+2) Y (Lift fuse (fun t => 3/2*firstVal t) f) +
    ranked L (k+3) Y (Lift (fuse ∘ fuse) (fun _ => 1) f) =
      prefixSum L k Y fun x T => f (topUp x) * completed L 3 T := by
  rw [ranked_lift hY hL k 1 id merge_one,ranked_lift hY hL k 2 fuse merge_two,
    ranked_lift hY hL k 3 _ merge_three,← prefix_add,← prefix_add]
  apply prefix_congr
  intro m hm _ _ _
  have hT := hY.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1)
  rw [slices_cube,parts_sum L hT]
  rfl

#print axioms ranked_prime
#print axioms ranked_quad
#print axioms ranked_cube
end EHReflect.Arithmetic
