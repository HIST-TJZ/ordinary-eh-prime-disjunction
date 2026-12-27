import EHReflect.Whole

/-! Change variables between prime endpoints and the same central
interval in both orientations. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Classical

def ambient (X : ℕ) := (Icc 1 X).filter (Central X)

variable {o : Mode} {X n m p : ℕ}

theorem ambient_mem : n ∈ ambient X ↔ n ∈ Icc 1 X ∧ Central X n := mem_filter

theorem board_subset (X : ℕ) : (board X).domain ⊆ ambient X :=
  fun _ h => ambient_mem.mpr ⟨(board_mem.mp h).range.1,(board_mem.mp h).central⟩

namespace Mode

def present (o : Mode) (X m n : ℕ) :=
  o.On X m n (o.push X m n) ∧ (o.push X m n).Prime

def price (o : Mode) (X m n : ℕ) :=
  if o.present X m n then Real.log (o.push X m n) else 0

theorem price_nn (o : Mode) (X m n : ℕ) : 0 ≤ o.price X m n := by
  rw [price]
  split
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem Location.price_le (h : o.Location X m) (hn : n ∈ ambient X) :
    o.price X m n ≤ Real.log X := by
  rw [price]
  split
  · rename_i hh
    have hi := (h.of_on (ambient_mem.mp hn).2 hh.1).1
    exact Real.log_le_log (by exact_mod_cast hh.2.pos)
      (by exact_mod_cast (interval_mem.mp hi).2.trans h.upper)
  · exact Real.log_natCast_nonneg _

theorem Location.pull_present (h : o.Location X m) (hp : p ∈ o.primeInterval X m) :
    o.pull X m p ∈ ambient X ∧ o.present X m (o.pull X m p) ∧
    o.push X m (o.pull X m p) = p := by
  obtain ⟨hi,ht⟩ := prime_interval.mp hp
  obtain ⟨hn,he⟩ := h.on_interval hi
  have hh := (h.of_on hn he).2.2
  refine ⟨ambient_mem.mpr ⟨(normal_range h.ge hn).1,hn⟩,?_,hh⟩
  rw [present,hh]
  exact ⟨he,ht⟩

theorem Location.primeSum_eq (h : o.Location X m) (f : ℕ → ℝ) :
    o.primeSum X m f = ∑ n ∈ ambient X, o.price X m n * f n := by
  simp only [primeSum,price,ite_mul,zero_mul,← sum_filter]
  apply sum_bij (fun p _ => o.pull X m p)
  · intro p hp
    have ht := h.pull_present hp
    exact mem_filter.mpr ⟨ht.1,ht.2.1⟩
  · intro p hp q hq he
    exact (h.pull_present hp).2.2.symm.trans ((congrArg (o.push X m) he).trans
      (h.pull_present hq).2.2)
  · intro n hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    have hh := h.of_on (ambient_mem.mp ha).2 hb.1
    exact ⟨o.push X m n,prime_interval.mpr ⟨hh.1,hb.2⟩,hh.2.1⟩
  · intro p hp
    rw [(h.pull_present hp).2.2]

#print axioms Location.primeSum_eq
end Mode
end EHReflect.Arithmetic
