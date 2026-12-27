import EHReflect.SizedGuard

/-! Uniform control of the head sieve at the selected width of each prefix. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

variable {o : Mode} {b η δ C : ℝ} {k X : ℕ} {g : Parts → ℝ} {x : Parts}

theorem head_kernel (hC : Guard X C) (hb : Sized X b)
    (hd : b ≤ δ) (hp : ∀ t, 0 ≤ g t) (hη : 0 < η) (hx : inBox x) :
    headPay δ η g x * Test.norm X (headShield x) ≤ 4*C * (g (topUp x)+η) := by
  have h₀ := hC.pos
  have hg := hp (topUp x)
  rw [headPay]
  split
  · rename_i hy
    have hl : b ≤ (1-x.sum)/4 := by linarith only [hb.pos,hd,hy]
    have hu : (1-x.sum)/4 ≤ 1 := by linarith only [box_sum_nonneg hx]
    have hz := hb.up hl hu
    have he := (hC.bound hz).2
    have hy' : 0 < 1-x.sum := by linarith only [hl,hb.pos]
    refine (mul_le_mul_of_nonneg_left he
      (mul_nonneg hy'.le (add_nonneg hg hη.le))).trans_eq ?_
    field_simp
    ring
  · rw [zero_mul]
    positivity

theorem head_value (hC : Guard X C) (hw : Window X (pre X)) (hb : Sized X b)
    (hd : b ≤ δ) (hp : ∀ t, 0 ≤ g t) (hη : 0 < η) (k : ℕ) :
    (headTest b δ η g).value X k {1} ≤
      (4*C^2/b) * probe X k (fun x => g (topUp x)+η) := by
  rw [headTest,Test.plain_value]
  apply probe_upper hw.log_pos
  intro x _ hx
  have hh := head_kernel hC hb hd hp hη hx
  obtain ⟨h₀,h₁⟩ := hC.bound hb
  rw [← mul_assoc]
  refine (mul_le_mul hh h₁ h₀ (mul_nonneg (by have := hC.pos; positivity)
    (add_nonneg (hp _) hη.le))).trans_eq ?_
  ring

#print axioms head_kernel
#print axioms head_value

end EHReflect.Resolution.SizedLimit
