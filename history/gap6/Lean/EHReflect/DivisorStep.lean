import EHReflect.ShortProfile
import EHReflect.PulseMass

/-! Exact removal of one marked prime and rescaling of its difference.
No distribution estimate or asymptotic approximation is involved. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit

variable {X Y p : ℕ} {L s : ℝ} {F : ℝ → ℝ}

theorem parts_remove (L : ℝ) (h : Squarefree Y) (hp : p ∈ Y.primeFactors) :
    (parts L Y).Perm (part L p :: parts L (Y/p)) := by
  have hd := Nat.dvd_of_mem_primeFactors hp
  have he := Opened.leftover h hd
  rw [(Nat.prime_of_mem_primeFactors hp).primeFactors,sdiff_singleton_eq_erase] at he
  have hu : p ∉ (Y/p).primeFactors := by simp [he]
  have hi : insert p (Y/p).primeFactors = Y.primeFactors := by rw [he,insert_erase hp]
  have hh := (toList_insert hu).map (part L)
  rw [hi,List.map_cons] at hh
  exact hh

theorem sieve_remove (L : ℝ) (h : Squarefree Y) (hp : p ∈ Y.primeFactors)
    (F : ℝ → ℝ) :
    sieve L F Y = sieve L (stepDiff F (part L p)) (Y/p) := by
  rw [sieve,Q_perm (parts_remove L h hp),Q_step]
  rfl

theorem scaled_remove (hs : 0 < s) (h : Squarefree Y) (hp : p ∈ Y.primeFactors)
    (hl : 0 < Real.log X) (F : ℝ → ℝ) :
    sieve (Real.log X) (rescale s F) Y =
      (coord X p/s) * sieve (Real.log X)
        (rescale s (quotientStep F (coord X p/s))) (Y/p) := by
  have ht : 0 < coord X p/s :=
    div_pos (div_pos (Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt))
      hl) hs
  have he : stepDiff (rescale s F) (part (Real.log X) p) =
      fun x => (coord X p/s) * rescale s (quotientStep F (coord X p/s)) x := by
    funext x
    rw [stepDiff,rescale,rescale,rescale,quotientStep,mul_div_cancel₀ _ ht.ne',stepDiff,add_div]
    rfl
  rw [sieve_remove _ h hp,he,sieve,sieve,Q,Q,diff_mul]

#print axioms scaled_remove
end EHReflect.Arithmetic
