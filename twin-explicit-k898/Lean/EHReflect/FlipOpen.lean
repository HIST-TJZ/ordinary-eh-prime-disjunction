import EHReflect.TiltConclusion

/-! Keep the prime and the interval fixed. Exchange only the two divisor assignments in the original CRT comparison. -/
noncomputable section
namespace EHReflect.Arithmetic.Test
open Short Finset Pack Opened Classical

def flipOpened (J : Test) (o : Mode) (X m k : ℕ) (K : Finset ℕ) :=
  (expansion X k K).dispatch (lastSet J.side) (firstSet J.side) o X m (J.coeff X)

def flipIndex (J : Test) (o : Mode) (X m k : ℕ) (K : Finset ℕ) (n : ℕ) :=
  ∑ z ∈ (expansion X k K).live X m,
    J.coeff X z * o.event X n (lastSet J.side z) (firstSet J.side z)

theorem flip_opened_eq (J : Test) (o : Mode) (X m k : ℕ) (K : Finset ℕ) :
    J.flipOpened o X m k K =
    o.primeSum X m (fun n => if passSmall X n then J.flipIndex o X m k K n else 0) := by
  classical
  unfold flipOpened dispatch Mode.screened Mode.primeSum flipIndex
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  split
  · rw [mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  · simp

variable {o : Mode} {δ M : ℝ} {X m n k : ℕ} {K : Finset ℕ} {J : Test}

theorem flipped_assignment (X k m : ℕ) (K : Finset ℕ) (s : Bool) :
    (expansion X k K).Assign (lastSet s) (firstSet s) X m :=
  ⟨fun i hi => (union_comm _ _).trans ((assigned X k m K s).joint i hi),
    fun i hi => ((assigned X k m K s).apart i hi).symm⟩

theorem ShortTest.flip_open_cost (t : J.ShortTest o X k K δ M) (h : o.Room X m δ) :
    |J.flipOpened o X m k K - normalVolume X m * J.main X k K| ≤
      M * (cost δ k X * (X/m)) := by
  rw [← forecast]
  exact (expansion_bound t.set k).compare (expansion_valid t.set k) h
    (flipped_assignment X k m K J.side) t.nn t.bound (t.support m)

theorem flip_index_eq (J : Test) (h : Routed X m (o.Z X n) (o.Y X n))
    (hk : K ⊆ insert 1 (primes X)) (k : ℕ) :
    J.flipIndex o X m k K n = J.actual X k K (o.Z X n) (o.Y X n) := by
  rw [actual_table J h.y,flipIndex]
  simp only [Mode.event_eq,mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_bij (fun z _ => label z)
  · intro z hz
    obtain ⟨hz,hy,hw⟩ := mem_filter.mp hz
    exact table_mem.mpr ((chosen_iff h hk).mp ⟨hz,hw,hy⟩)
  · intro a _ b _ h'
    exact congrArg unpack h'
  · intro w hw
    have hh : label (unpack w) ∈ J.table (o.Z X n) (o.Y X n) k K := hw
    obtain ⟨hz,hy,hz'⟩ := (chosen_iff h hk).mpr (table_mem.mp hh)
    exact ⟨unpack w,mem_filter.mpr ⟨hz,hz',hy⟩,rfl⟩
  · intro _ _
    rfl

#print axioms flip_index_eq
#print axioms ShortTest.flip_open_cost
end EHReflect.Arithmetic.Test
