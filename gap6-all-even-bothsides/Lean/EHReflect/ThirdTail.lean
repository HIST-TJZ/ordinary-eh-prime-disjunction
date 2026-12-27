import EHReflect.FixedRows

/-! The coarse sieve is bounded on the complement of its small-factor
tail. There the finer sieve is eventually exactly one. -/
noncomputable section
namespace EHReflect.Limit
open MeasureTheory Filter Set Topology Moments Path

def third (b : ℝ) := marked first last b 2 List.prod
def tiny (ρ : ℝ) := {w | least (last w) < ρ}
def coarse (ρ : ℝ) := ((2:ℝ)^⌈2/ρ⌉₊)^2

theorem third_pos (b : ℝ) (w : Pair) : 0 ≤ third b w :=
  marked_nn forwardFacing b 2 (fun _ hl => (pos_product hl).le) w

theorem coarse_nn (ρ : ℝ) : 0 ≤ coarse ρ := sq_nonneg _

theorem compare_third {ρ b : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hb : 0 < b) (hb' : b ≤ ρ) (a : ℝ) (w : Pair) (hs : |(last w).sum-1| ≤ 1) :
    third a w ≤ (tiny ρ).indicator (third a) w + coarse ρ * third b w := by
  by_cases hw : w ∈ tiny ρ
  · rw [indicator_of_mem hw]
    exact le_add_of_nonneg_right (mul_nonneg (coarse_nn _) (third_pos _ _))
  have ht : ρ ≤ least (last w) := le_of_not_gt hw
  have hlen := rank_bound hρ hρ'.le (show (last w).sum ≤ 2 by linarith [(abs_le.mp hs).2]) ht
  have h₀ : square a (last w) ≤ coarse ρ :=
    square_bound.trans (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) hlen) _)
  have h₁ := square_rough hb (hb'.trans hρ'.le) (hb'.trans ht)
  rw [indicator_of_not_mem hw,zero_add,third,third,marked,marked,h₁]
  split
  · have hp := pos_product w.1.2
    change 0 < (first w).prod at hp
    rw [mul_one,mul_comm (coarse ρ)]
    exact mul_le_mul_of_nonneg_left h₀ (by positivity)
  · simp

variable {ι β : Type*} {u : Ultrafilter ι} {F : ι → Row β Pair}

theorem compare_rows {r : Row β Pair} (hp : r.Pos)
    (hs : Holds r (fun w => |(last w).sum-1| ≤ 1))
    {ρ b : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hb : 0 < b) (hb' : b ≤ ρ) (a : ℝ) :
    r.eval (third a) ≤ r.eval ((tiny ρ).indicator (third a)) + coarse ρ * r.eval (third b) := by
  rw [← Row.smul,← Row.add]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hw : r.w i = 0
  · rw [hw,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (compare_third hρ hρ' hb hb' a _ (hs i hi hw)) (hp i hi)

def ThirdTail (u : Ultrafilter ι) (F : ι → Row β Pair) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ i in (u : Filter ι),
    (F i).eval ((tiny ρ).indicator (third a)) ≤ ε

theorem ThirdTail.vanish {j : ℕ} (ht : ThirdTail u F (width j))
    (hp : ∀ᶠ i in (u : Filter ι), (F i).Pos) (hs : unitRows u F last)
    {M : ℕ → ℝ} (hM : Tendsto M atTop (𝓝 0))
    (h₀ : 0 ≤ M j)
    (h₁ : Tendsto (fun i => (F i).eval (third (width j))) u (𝓝 (M j)))
    (h₂ : ∀ᶠ k in atTop, Tendsto (fun i => (F i).eval (third (width k))) u (𝓝 (M k))) :
    M j = 0 := by
  apply fixed_zero_of_cutoffs (S:=fun k i => (F i).eval (third (width k))) hM h₀ h₁ h₂
  intro ε he
  obtain ⟨ρ,hρ,hρ',h⟩ := ht ε he
  refine ⟨coarse ρ,?_⟩
  filter_upwards [eventually_ge_atTop 2,width_zero.eventually (gt_mem_nhds hρ)] with k hk hw
  filter_upwards [hp,hs 1 one_pos,h] with i hi hs' ht'
  exact (compare_rows hi hs' hρ hρ' (width_pos hk) hw.le _).trans (add_le_add_right ht' _)

#print axioms ThirdTail.vanish
end EHReflect.Limit
