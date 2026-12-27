import EHReflect.OppFront

/-! Odd moments of the exchanged forward column are small because its singleton is absent. -/
noncomputable section
namespace EHReflect.Resolution.Alternate
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo Moments.Completion

structure Budget (m L a G q : ℕ) : Prop where
  main : 1 ≤ m
  depth : m ≤ 1048576
  capacity : L+1 ≤ a
  size : G ≤ 2^a
  limit : a+6 ≤ 64*m
  degree : L+2*a+6 ≤ G
  interior : 303+2*G+2*a+q ≤ 64*m
  total : 6+5+3*(L+a+4)+a+2 ≤ q

variable {m L a G q : ℕ} {v : Ultrafilter ℕ} {S : ℕ → ℕ} {c : Parts → ℝ}

theorem Budget.odd (b : Budget m L a G q) (h : Data v S m c)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Odd w.length)
    (hu : Up 2 (grade w:ℝ) G) (hr : w.length ≤ 2^a) :
    integralMom c w ≤ Four.dy q := by
  have hm := pairGe b.main
  have hx := width_pos hm
  have hc := h.done
  obtain ⟨h₁,h₂⟩ := hc.budget_kernel hx le_rfl newRates.nn (le_refl 1)
    (by rw [mul_one]; positivity)
  simp only [one_pow,mul_one] at h₁ h₂
  have ht := Coupling.stable (depth_binary b.depth) hm (signed_all hc.basic _)
    (signed_sym hc.symm _) (budget_nn newRates.nn) h₁ h₂ hlen hpos hu hr b.size
  rw [← odd_moment hc.basic _ hlen ho,h.missing,sub_zero] at ht
  have hv := (((up2 64 6 (by norm_num) (by norm_num)).mul (hu.pow 2)).mul
    ((up2Pow a).pow 2)).mul ((Balance.upCharge.mul budgetHi).mul (Weighted.wide m))
  exact (le_abs_self _).trans (ht.trans (hv.le (downDy q)
    (by have := b.interior; norm_num only [Nat.cast_ofNat];omega)))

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

end EHReflect.Resolution.Alternate
