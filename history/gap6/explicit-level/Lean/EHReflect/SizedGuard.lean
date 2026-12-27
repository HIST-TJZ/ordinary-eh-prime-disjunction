import EHReflect.SizedRaw

/-! The bound is eventual uniformly in all available positive scales, since the presieve tends to infinity. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

variable {X : ℕ} {b B D₁ C : ℝ} {F : ℝ → ℝ}

theorem paired_bound (hw : Window X (pre X)) (hb : 0 < b) (hb' : b ≤ 1)
    (hv : 1 ≤ b*Real.log X) (hl : Real.log (pre X) ≤ 2*(b*Real.log X))
    (hF : Ends F) (h : SmoothCost 6 B F)
    (hd : SmoothCost 1 D₁ F) (hB : 132*B ≤ Real.log (pre X)) :
    0 ≤ paired X b F ∧ paired X b F ≤ cap D₁/b := by
  have hn := hw.D_pos
  have hl' := hw.log_pos
  have hc : 0 ≤ cap D₁ := by unfold cap; positivity
  refine ⟨mul_nonneg (factor_pos hw).le (Short.square_nn (prime_large _ _) _ _),?_⟩
  have hs := square hw hv (mul_le_of_le_one_left hl'.le hb') hl hF h hd (by linarith only [hl,hB])
  have he := hs.trans (mul_le_mul_of_nonneg_left (D_lower hw.le) hc)
  rw [paired,factor,div_mul_eq_mul_div,div_le_div_iff₀ hn hb]
  convert he using 1
  ring


def ceiling : ℝ := 2^34
def allowance : ℝ := 2^70

theorem ceilingPos : 0 < ceiling := by unfold ceiling; positivity
theorem allowNN : 0 ≤ allowance := by unfold allowance; positivity
theorem priced : 4*ceiling^2 ≤ allowance := by norm_num [ceiling,allowance]

theorem shortCost : cap (transitionPrice 1) ≤ ceiling := by
  norm_num [cap,ceiling,transitionPrice,productPrice,inversePrice,atomPrice,Nat.factorial]

structure Guard (X : ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  bound : ∀ {b : ℝ}, Sized X b → 0 ≤ Test.norm X (shield b) ∧ Test.norm X (shield b) ≤ C/b

theorem guardEventually : ∀ᶠ X in atTop, Guard X ceiling := by
  filter_upwards [window_eventual,
    pre_log_top.eventually (eventually_ge_atTop (132*transitionPrice 6))] with X hw hv
  refine ⟨ceilingPos,?_⟩
  intro b hb
  rw [shield_norm]
  have ht := paired_bound hw hb.pos hb.le hb.large hb.pre_le base_ends
    (base_numeric 6) (base_numeric 1) hv
  exact ⟨ht.1,ht.2.trans (div_le_div_of_nonneg_right shortCost hb.pos.le)⟩

#print axioms paired_bound
#print axioms priced
#print axioms shortCost
#print axioms guardEventually

end EHReflect.Resolution.SizedLimit
