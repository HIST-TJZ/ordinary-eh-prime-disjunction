import EHReflect.WeightMass

/-! Pay for powers of the geometric degree only on the interior moment. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Geo

variable {m p t u w G q L r a n i : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {s : Bool} {g c : Parts → ℝ}

theorem gradeBound (hi : i ≤ L) (hr : r ≤ 2^a)
    (hg : L+2*a+6 ≤ G) :
    Up 2 ((4*Speed.length i a*r:ℕ):ℝ) G := by
  have hu := (up2 4 2 (by norm_num) (by norm_num)).mul (orderBound (i+a+2))
  rw [Speed.length]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  exact (hu.mul (up2 r a (by positivity) (by exact_mod_cast hr))).raise (by omega)

theorem Budget.probe (h : Budget m p t u w G q)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Opposite.Other v T numericRates (sieve u))
    (hg : FrontData v T numericRates s (2^m) g)
    (hc : RearData v T numericRates s (2^m) g c)
    (hn : n < r) (ha : Even (n+1)) (hi : i ≤ L) (hr : r ≤ 2^a)
    (hG : L+2*a+6 ≤ G) :
    (∫ l, c l*Geo.probe (Speed.length i a) l ∂simplex n 1) ≤
      Four.dy q * (∫ l, Geo.probe (Speed.length i a) l ∂simplex n 1) := by
  have hM : 1 ≤ Speed.length i a := le_trans (by decide : 1 ≤ 2) (orderLarge _)
  apply probeComparison hc.done.basic _ (gradeSuffices hn hM)
  intro l hl hp hw
  apply h.even he ho hg hc (by omega) hp (by rw [hl];exact ha)
  have hv := gradeBound hi hr hG
  exact ⟨le_rfl,Nat.cast_nonneg _,(show (grade l:ℝ) ≤ ((4*Speed.length i a*r:ℕ):ℝ)
    by exact_mod_cast hw).trans hv.hi⟩

theorem factorBound (hi : i ≤ L) (a q : ℕ) :
    Up 2 (Four.dy q * (512*Four.dy i ^ 2 * (81*(Speed.length i a:ℝ)^4)))
      (2*(L:ℤ)+4*a+32-q) := by
  have hs := (up2 512 9 (by norm_num) (by norm_num)).mul ((upDy i).pow 2)
  have ht := (up2 81 7 (by norm_num) (by norm_num)).mul ((orderBound (i+a+2)).pow 4)
  exact ((upDy q).mul (hs.mul ht)).raise (by norm_num only [Nat.cast_ofNat];omega)

#print axioms gradeBound
#print axioms Budget.probe
#print axioms factorBound
end EHReflect.Resolution.Weighted
