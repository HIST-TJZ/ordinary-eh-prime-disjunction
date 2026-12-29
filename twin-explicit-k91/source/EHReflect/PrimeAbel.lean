import EHReflect.ResidueArray
import EHReflect.Collision

/-! The progression q=1 suffices for the one-dimensional weighted
prime distribution. This is a discrete partial summation argument. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Filter

def mertens (Y : ℕ) := ∑ p ∈ range (Y+1), if p.Prime then Real.log p / p else 0
def harmNum (Y : ℕ) := ∑ i ∈ range Y, 1 / ((i:ℝ)+1)

theorem mertens_primes (Y : ℕ) :
    mertens Y = ∑ p ∈ Short.below Y, Real.log p / p := by
  rw [mertens,← sum_filter]
  have he : (range (Y+1)).filter Nat.Prime = Short.below Y := by
    ext p
    rw [mem_filter,mem_range,below_mem]
    exact ⟨fun h => ⟨h.2,Nat.le_of_lt_succ h.1⟩,fun h => ⟨Nat.lt_succ_of_le h.2,h.1⟩⟩
  rw [he]

theorem harmNum_sum (Y : ℕ) : harmNum Y = ∑ i ∈ Icc 1 Y, 1/(i:ℝ) := by
  apply sum_bij (fun i _ => i+1)
  · intro i hi
    exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
  · intro _ _ _ _ e; omega
  · intro n hn
    rw [mem_Icc] at hn
    exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
  · intro i _
    push_cast
    rfl

theorem harmNum_bounds (Y : ℕ) :
    Real.log Y ≤ harmNum Y ∧ harmNum Y ≤ logOne Y := by
  rw [harmNum_sum]
  refine ⟨?_,reciprocal_le (Subset.refl _)⟩
  simpa only [Nat.floor_natCast,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    one_div] using log_le_harmonic_floor (Y:ℝ) (Nat.cast_nonneg Y)

def abelSum (f : ℕ → ℝ) (Y : ℕ) := f Y / ((Y:ℝ)+1) +
  ∑ i ∈ range Y, f (i+1) * (1 / ((i:ℝ)+1) - 1 / ((i:ℝ)+1+1))

theorem abel_step (f : ℕ → ℝ) (Y : ℕ) :
    abelSum f (Y+1) = abelSum f Y + (f (Y+1) - f Y)/((Y:ℝ)+1) := by
  rw [abelSum,abelSum,sum_range_succ,Nat.cast_add,Nat.cast_one]
  ring

theorem abel_theta (Y : ℕ) :
    abelSum (fun n => theta n - (n:ℝ)) Y = mertens Y - harmNum Y := by
  induction Y with
  | zero => simp [abelSum,mertens,theta,harmNum]
  | succ Y ih =>
    rw [abel_step,ih]
    simp only [theta,mertens,harmNum,sum_range_succ (n:=Y+1),
      sum_range_succ (n:=Y) (f:=fun i : ℕ => 1/((i:ℝ)+1)),Nat.cast_add,Nat.cast_one]
    split <;> ring

theorem abel_affine (a b : ℝ) (Y : ℕ) :
    abelSum (fun n => a*(n:ℝ)+b) Y = a * harmNum Y + b := by
  induction Y with
  | zero => simp [abelSum,harmNum]
  | succ Y ih =>
    rw [abel_step,ih,harmNum,harmNum,sum_range_succ,Nat.cast_add,Nat.cast_one]
    ring

theorem abel_dom {f g : ℕ → ℝ} (h : ∀ n, |f n| ≤ g n) (Y : ℕ) :
    |abelSum f Y| ≤ abelSum g Y := by
  rw [abelSum,abelSum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans ?_))
  · rw [abs_div,abs_of_pos (by positivity : 0 < (Y:ℝ)+1)]
    exact div_le_div_of_nonneg_right (h _) (by positivity)
  apply sum_le_sum
  intro i _
  have ht : 0 ≤ 1 / ((i:ℝ)+1) - 1 / ((i:ℝ)+1+1) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [abs_mul,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right (h _) ht

#print axioms abel_theta
#print axioms abel_dom
end EHReflect.Arithmetic
