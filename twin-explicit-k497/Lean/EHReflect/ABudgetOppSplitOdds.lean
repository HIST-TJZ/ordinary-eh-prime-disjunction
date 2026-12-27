import EHReflect.ABudgetOdd
import EHReflect.ABudgetForwardBudget
import EHReflect.CoupleStable
import EHReflect.ABudgetFlipFront

/-! Odd moments of the exchanged forward column are small because its singleton is absent. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetOppSplit
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo Moments.Completion
open ABudgetFlip (Data)
open ABudgetRateHalf (amount)
open ABudget (oddCharge oddCharge_up forwardBudget forwardBudget_nn forwardSharper fullWidthExact)

structure Budget (m L a G q : ℕ) : Prop where
  main : 1 ≤ m
  depth : m ≤ 63
  size : G ≤ 2^a
  limit : a+6 ≤ 64*m
  degree : L+2*a+6 ≤ G
  interior : 61+2*G+2*a+q ≤ 64*m
  total : 6+5+3*(L+a+4)+2 ≤ q

variable {m L a G q : ℕ} {v : Ultrafilter ℕ} {S : ℕ → ℕ} {c : Parts → ℝ}

theorem Budget.odd (b : Budget m L a G q) (h : Data v S m c)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Odd w.length)
    (hu : Up 2 (grade w:ℝ) G) (hr : w.length ≤ 2^a) :
    integralMom c w ≤ Four.dy q := by
  have hm := pairGe b.main
  have hx := width_pos hm
  have hc := h.done
  obtain ⟨h₁,h₂⟩ := forwardSharper hm (by unfold amount; positivity) hc
  have hd := Balanced.all (signed_all hc.basic _) (signed_sym hc.symm _) hx
    (forwardBudget_nn (by unfold amount; positivity)) h₁ h₂ (fullWidthExact m)
  have hu' : (grade w:ℝ) ≤ 2^G := by simpa only [zpow_natCast] using hu.hi
  have ht := Coupled.ranked (signed_all hc.basic _) (signed_sym hc.symm _)
    (by unfold Balanced.cap; exact mul_nonneg (mul_nonneg (by positivity) (forwardBudget_nn (by unfold amount; positivity))) hx.le) hd hlen hpos hu' hr b.size
  rw [← odd_moment hc.basic _ hlen ho,h.missing,sub_zero] at ht
  have hcap : Balanced.cap (forwardBudget amount) (width (2^m)) (64*m+64*m) =
      oddCharge m*forwardBudget amount*width (2^m) := by
    unfold Balanced.cap oddCharge
    push_cast
    ring
  rw [hcap] at ht
  have hF : Up 2 (forwardBudget amount) 40 := by
    unfold forwardBudget
    exact by constructor <;> norm_num [ABudgetRateHalf.amount]
  have hv := (((up2 64 6 (by norm_num) (by norm_num)).mul (hu.pow 2)).mul
    ((up2Pow a).pow 2)).mul (((oddCharge_up m b.depth).mul hF).mul (Weighted.wide m))
  have hv' : 64*(grade w:ℝ)^2*(2^a)^2*(oddCharge m*forwardBudget amount*width (2^m)) ≤ Four.dy q :=
    hv.le (downDy q) (by have := b.interior; norm_num only [Nat.cast_ofNat];omega)
  exact (le_abs_self _).trans (ht.trans hv')

theorem Budget.probe (b : Budget m L a G q) (h : Data v S m c)
    {n : ℕ} (hn : n < 2^a) (ho : Odd (n+1)) :
    (∫ t, c t*Geo.probe (Speed.length L a) t ∂simplex n 1) ≤
      Four.dy q*(∫ t, Geo.probe (Speed.length L a) t ∂simplex n 1) := by
  have hu := gradeBound (le_refl L) (le_refl (2^a:ℕ)) b.degree
  have hm : 1 ≤ Speed.length L a := le_trans (by decide : 1 ≤ 2) (orderLarge _)
  apply probeComparison h.done.basic _ (gradeSuffices hn hm)
  intro w hw hp hg
  exact b.odd h (by omega) hp (by rw [hw];exact ho)
    ⟨le_rfl,Nat.cast_nonneg _,(Nat.cast_le.mpr hg).trans hu.hi⟩ (by omega)

#print axioms Budget.odd
#print axioms Budget.probe

end EHReflect.Resolution.ABudgetOppSplit
