import EHReflect.WholeRoute
import EHReflect.MassPrice

/-! Sum the marked prime charts. At each regular integer the result
is precisely the original board mass times the arithmetic test. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Filter Classical

structure Stage (o : Mode) (X : ℕ) (δ : ℝ) : Prop where
  allowed : o.Allowed
  base : (Mode.direct false).Band X 1
  room : ∀ m ∈ o.multipliers X, o.Room X m δ

variable {o : Mode} {X n m k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test}

theorem Mode.Allowed.stage (ho : o.Allowed) (hδ : 0 < δ) :
    ∀ᶠ X in atTop, GoodBase (X) → Stage o X δ := by
  have hd : (Mode.direct false).Allowed := trivial
  filter_upwards [hd.band,ho.room hδ] with X hb hr
  intro hX
  exact ⟨ho,hb hX 1 (mem_singleton.mpr rfl),hr hX⟩

namespace Test

def inflow (J : Test) (o : Mode) (X k : ℕ) (K : Finset ℕ) (n : ℕ) :=
  ∑ m ∈ o.multipliers X, o.factorMark X m *
    (o.price X m n * (if passSmall X n then J.indexSum o X m k K n else 0))

def outgoing (J : Test) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  ∑ m ∈ o.multipliers X, o.factorMark X m * J.opened o X m k K

def original (J : Test) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  ∑ n ∈ (board X).domain, o.mass (board X) n * J.actual X k K (o.Y X n) (o.Z X n)

theorem outgoing_sum (h : Stage o X δ) (J : Test) (k : ℕ) (K : Finset ℕ) :
    J.outgoing o X k K = ∑ n ∈ ambient X, J.inflow o X k K n := by
  rw [outgoing]
  simp only [inflow]
  rw [sum_comm (s:=ambient X)]
  apply sum_congr rfl
  intro m hm
  rw [opened_eq,(h.room m hm).toLocation.primeSum_eq,mul_sum]

theorem ShortTest.inflow_eq (t : J.ShortTest o X k K δ M) (h : Stage o X δ)
    (hn : Whole X n) :
    J.inflow o X k K n = o.mass (board X) n * J.actual X k K (o.Y X n) (o.Z X n) := by
  rw [inflow,o.mass_price (ambient_mem.mpr ⟨hn.range.1,hn.central⟩),sum_mul]
  apply sum_congr rfl
  intro m hm
  rw [if_pos hn.small,mul_assoc]
  by_cases hp : o.present X m n
  · rw [J.index_eq (hn.routed (h.room m hm).toLocation hp.1) t.set k]
  · rw [Mode.price,if_neg hp,zero_mul,zero_mul]

theorem inflow_zero (h : ¬ passSmall X n) (J : Test) (o : Mode) (k : ℕ) (K : Finset ℕ) :
    J.inflow o X k K n = 0 := by simp only [inflow,if_neg h,mul_zero,sum_const_zero]

#print axioms ShortTest.inflow_eq
#print axioms outgoing_sum
end Test
end EHReflect.Arithmetic
