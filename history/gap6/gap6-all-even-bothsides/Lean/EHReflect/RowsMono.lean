import EHReflect.PlainTest
import EHReflect.BoardEnd
import EHReflect.TopProbe

/-! A comparison principle on the actual integer columns. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit

structure RealColumn (X Y : ℕ) : Prop where
  large : 18 ≤ X
  lo : X ≤ 3*Y
  hi : Y ≤ X
  sq : Squarefree Y
  primes_mem : Y.primeFactors ⊆ primes X

variable {X n Y Z : ℕ} {o : Mode}

theorem Whole.left_real (h : Whole X n) : RealColumn X n :=
  ⟨h.valid.large,h.central.1,(mem_Icc.mp h.range.1).2,h.valid.base,
    fun _ hp => (eligible_mem.mp (h.eligible_base hp)).1⟩

theorem Whole.side_real (h : Whole X n) (s : Bool) : RealColumn X (reflected s X n) :=
  ⟨h.valid.large,(central_side h.valid.large h.central s).1,
    (central_side h.valid.large h.central s).2,h.valid.sides s,
    fun _ hp => (eligible_mem.mp (h.eligible_side s hp)).1⟩

theorem Whole.both_real (h : Whole X n) (o : Mode) :
    RealColumn X (o.Y X n) ∧ RealColumn X (o.Z X n) := by
  cases o with
  | direct s => exact ⟨h.left_real,h.side_real (!s)⟩
  | reverse s _ => exact ⟨h.side_real s,h.side_real (!s)⟩

theorem Mode.Allowed.mass_nn (ho : o.Allowed) (hn : n ∈ (board X).domain) :
    0 ≤ o.mass (board X) n := by
  rw [mass_price o (board_subset X hn)]
  exact sum_nonneg fun m hm => mul_nonneg (ho.mark_bounds hm).1 (o.price_nn X m n)

theorem Mode.Allowed.count_mono (ho : o.Allowed) {f g : ℕ → ℕ → ℝ}
    (h : ∀ Y Z, RealColumn X Y → RealColumn X Z → f Y Z ≤ g Y Z) :
    o.count (board X) f ≤ o.count (board X) g := by
  unfold count
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => ?_) (board X).nn
  obtain ⟨hy,hz⟩ := (board_mem.mp hn).both_real o
  exact mul_le_mul_of_nonneg_left (h _ _ hy hz) (ho.mass_nn hn)

theorem Mode.Allowed.loss_nonneg (ho : o.Allowed) : 0 ≤ o.loss := by
  cases o with
  | direct => exact le_rfl
  | reverse => exact mul_nonneg (by norm_num) ho.1.le

theorem RealColumn.log_pos (h : RealColumn X Y) : 0 < Real.log X :=
  Real.log_pos (by exact_mod_cast (show 1 < X by have := h.large; omega))

theorem RealColumn.part_le (h : RealColumn X Y) : part (Real.log X) Y ≤ 1 := by
  apply (div_le_iff₀ h.log_pos).mpr
  rw [one_mul]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h.sq.ne_zero)
    (by exact_mod_cast h.hi)

theorem RealColumn.near (h : RealColumn X Y) :
    |part (Real.log X) Y - 1| ≤ Real.log 3 / Real.log X :=
  central_part h.large h.lo h.hi

#print axioms Mode.Allowed.count_mono
end EHReflect.Arithmetic
