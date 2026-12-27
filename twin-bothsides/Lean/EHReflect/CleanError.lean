import EHReflect.SmallBundle

/-! The screened weight and a single large configuration. The constant
is the same in all orientations and every mark interval. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset

variable {o : Mode} {X m : ℕ} {U V : Finset ℕ}

theorem Location.vol_nn (h : o.Location X m) : 0 ≤ o.volume X m :=
  sub_nonneg.mpr (by exact_mod_cast h.end_bounds.2.1)

theorem join_error {x y z a b c t e V : ℝ}
    (hv : 0 ≤ V) (h : |x-y| ≤ z) (h₁ : |y - V*a| ≤ e)
    (h₂ : |z - V*b| ≤ e) (ha : |c-a| ≤ t) (hb : b ≤ t) :
    |x-V*c| ≤ 2*e + 2*V*t := by
  obtain ⟨h₃,h₄⟩ := abs_le.mp h
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₁
  have h₇ := (abs_le.mp h₂).2
  obtain ⟨h₈,h₉⟩ := abs_le.mp ha
  rw [abs_le]
  constructor <;> linarith only [h₃,h₄,h₅,h₆,h₇,mul_le_mul_of_nonneg_left hb hv,
    mul_le_mul_of_nonneg_left h₈ hv,mul_le_mul_of_nonneg_left h₉ hv]

theorem Sift.screened_error (h : o.Sift X m) (hX : GoodBase (X)) (hw : Window X (pre X))
    (hu : U ∪ V ⊆ eligible X m) (hd : Disjoint U V) :
    |o.screened X m U V - o.volume X m / tot (U ∪ V) * smallProduct X| ≤
    2*o.fee X m (Short.val (U ∪ V)) + 2*(o.volume X m / tot (U ∪ V))*smallTail X :=
  join_error (div_nonneg h.toLocation.vol_nn (tot_nn (primes_mono (eligible_primes _ _) hu)))
    (h.binary_le U V) (h.retained_le hu hd) (h.remainder_le hu hd)
    (small_both hX hw).1 (small_both hX hw).2

#print axioms Sift.screened_error
end EHReflect.Arithmetic.Mode
