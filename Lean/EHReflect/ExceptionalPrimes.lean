import EHReflect.JoinPack

/-! Large primes dividing the moving discriminant or the marked
multiplier. No uniformity in a singular series is presumed. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Classical

def exceptional (X m : ℕ) := (primes X).filter fun p => p ∣ obstruction X * m

variable {o : Mode} {X m p : ℕ} {S : Finset ℕ}

theorem eligible_iff (hs : S ⊆ primes X) :
    S ⊆ eligible X m ↔ Disjoint (exceptional X m) S := by
  rw [disjoint_left]
  constructor
  · intro h p hp he
    have hu := (eligible_mem.mp (h he)).2
    exact (prime_large _ _ p (hs he)).dvd_mul.mp (mem_filter.mp hp).2 |>.elim hu.1 hu.2
  · intro h p hp
    refine eligible_mem.mpr ⟨hs hp,fun e => ?_,fun e => ?_⟩
    · exact h (a:=p) (mem_filter.mpr ⟨hs hp,dvd_mul_of_dvd_left e m⟩) hp
    · exact h (a:=p) (mem_filter.mpr ⟨hs hp,dvd_mul_of_dvd_right e (obstruction X)⟩) hp

theorem Mode.Location.mark_le (h : o.Location X m) : m ≤ X := by
  have := h.small
  omega

theorem Mode.Location.disc_bound (h : o.Location X m) :
    0 < obstruction X * m ∧ obstruction X * m ≤ X^5 := by
  have hx := h.ge
  have hn : 0 < X := by omega
  have hm := h.pos
  have h₁ : 6*X ≤ X^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have h₂ : X+6 ≤ X^2 := by nlinarith
  unfold obstruction
  exact ⟨by positivity,(Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h.mark_le).trans_eq (by ring)⟩

theorem Mode.Band.exceptional_card (h : o.Band X m) :
    ((exceptional X m).card:ℝ) ≤ 5 * Real.log X := by
  obtain ⟨ha,hb⟩ := h.toLocation.disc_bound
  have he := sum_log_dvd ha (prime_large X (pre X))
  calc
    _ = ∑ _ ∈ exceptional X m, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ exceptional X m, Real.log p := by
      apply sum_le_sum
      intro p hp
      exact h.window.lower.trans (Real.log_le_log h.window.pos
        (by exact_mod_cast (large_mem.mp (mem_filter.mp hp).1).2.2.le))
    _ ≤ Real.log (obstruction X*m : ℕ) := he
    _ ≤ Real.log ((X:ℝ)^5) := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hb)
    _ = _ := by rw [Real.log_pow,Nat.cast_ofNat]

#print axioms Mode.Band.exceptional_card
end EHReflect.Arithmetic
