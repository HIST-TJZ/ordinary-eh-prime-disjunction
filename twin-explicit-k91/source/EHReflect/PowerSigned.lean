import EHReflect.PowerDomain
import EHReflect.PowerDerivative

/-! The signed short power has genuine EH modulus slack. Its
one-column model converges uniformly on the active prefixes. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments Finset

def powerLane (j : ℕ) (h : ℝ) (x : Parts) :=
  Lane.linear (shortPower j (1-x.sum) h)
def powerTest (j : ℕ) (h b : ℝ) (g : Parts → ℝ) :=
  Test.plain (g ∘ topUp) (powerLane j h) (fun _ => shield b)
def powerCore (X j : ℕ) (h : ℝ) (g : Parts → ℝ) (x : Parts) :=
  g (topUp x) * Test.norm X (powerLane j h x)
def leading (j : ℕ) (g : Parts → ℝ) (t : Parts) :=
  g t * powerSlope j (firstVal t)

variable {o : Mode} {b D h B : ℝ} {X k j : ℕ} {g : Parts → ℝ}

theorem power_value (X k j : ℕ) (b h : ℝ) (g : Parts → ℝ) :
    (powerTest j h b g).value X k {1} =
      probe X k (powerCore X j h g) * paired X b baseSieve := by
  rw [powerTest,Test.plain_value,mul_comm _ (paired _ _ _),← probe_mul]
  apply congrArg (probe X k)
  funext x
  rw [powerCore,shield_norm,Function.comp_apply]
  ring

namespace PowerDomain

variable (p : PowerDomain o b k D g)
include p

theorem short (hc : ∀ y, y ≤ 1 → SmoothCost 6 B (shortPower j y (cutoff b o.loss)))
    (hl : 0 < Real.log X) :
    (powerTest j (cutoff b o.loss) b g).ShortTest o X k {1} (b+o.loss) (D*B) := by
  apply Test.Local.short _ hl (singleton_subset_iff.mpr (mem_insert_self _ _))
    (mul_nonneg p.bounded.pos (hc 1 le_rfl).nn)
  intro x hx hu q hq _
  obtain rfl := mem_singleton.mp hq
  have hh := hc (1-x.sum) (sub_le_self _ (box_sum_nonneg hu))
  refine ⟨B,1,1-x.sum-cutoff b o.loss,2*b,
    Lane.linear_ctrl hh.bound (fun _ ht => short_zero j p.span ht.le),shield_ctrl p.pos,?_,?_⟩
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_right (p.bounded.bound x hx hu) hh.nn
  · rw [coord,part_one,add_zero]
    exact p.linear_width x

theorem core_distance (hc : ∀ y, y ≤ 1 → SmoothCost 6 B (shortPower j y (cutoff b o.loss)))
    (hw : Window X (pre X)) :
    |probe X k (powerCore X j (cutoff b o.loss) g) -
      probe X k (leading j g ∘ topUp)| ≤
      2^k * (D * (70*B * (Real.log (pre X)/Real.log X))) := by
  have hn : 0 ≤ D * (70*B * (Real.log (pre X)/Real.log X)) :=
    mul_nonneg p.bounded.pos (mul_nonneg (mul_nonneg (by norm_num) (hc 1 le_rfl).nn)
      (floor_size hw).pos.le)
  apply probe_distance hw.log_pos hn
  intro x hx hu
  simp only [powerCore,Function.comp_apply,leading,top_first,powerLane,← mul_sub,abs_mul]
  by_cases he : (g ∘ topUp) x = 0
  · change g (topUp x) = 0 at he
    rw [he,abs_zero,zero_mul]
    exact hn
  have hy : 2*cutoff b o.loss < 1-x.sum := by linarith only [p.high he,p.span]
  have hz := sub_le_self (1:ℝ) (box_sum_nonneg hu)
  exact mul_le_mul (p.bounded.bound x hx hu) (slope_error hw p.span hy hz (hc _ hz))
    (abs_nonneg _) p.bounded.pos

#print axioms short
#print axioms core_distance
end PowerDomain
end EHReflect.Arithmetic
