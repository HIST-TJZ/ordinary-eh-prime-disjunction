import EHReflect.WeightGrade

/-! Dyadic cells with their own cutoff. Scale before summing over ranks and minima. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Geo

variable {m p t u w G q L r a n i l : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {s : Bool} {g c : Parts → ℝ}

def cell (x y : Pair → Parts) (b : ℝ) (a n i : ℕ) : Pair → ℝ :=
  factor n i • marked x y b n (Geo.probe (Speed.length i a))

def cellCap (L a l : ℕ) := Four.dy (L+a+l+29)

theorem cellNN {x y : Pair → Parts} (hx : Facing x y) (b : ℝ) (a n i : ℕ) (z : Pair) :
    0 ≤ cell x y b a n i z :=
  mul_nonneg (factor_pos n i).le (marked_nn hx b n (probeNN _) z)

theorem Budget.cellPrice (h : Budget m p t u w G q)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Opposite.Other v T numericRates (sieve u))
    (hg : FrontData v T numericRates s (2^m) g)
    (hc : RearData v T numericRates s (2^m) g c)
    (hn : n < r) (ha : Even (n+1)) (hi : i ≤ L) (hr : r ≤ 2^a)
    (hG : L+2*a+6 ≤ G) (hq : 3*L+5*a+l+62 ≤ q) :
    factor n i * (∫ z, c z*Geo.probe (Speed.length i a) z ∂simplex n 1) < cellCap L a l := by
  have hh := h.probe he ho hg hc hn ha hi hr hG
  have h₁ := mul_le_mul_of_nonneg_left hh (factor_pos n i).le
  rw [mul_left_comm] at h₁
  have h₂ := massBound (M:=Speed.length i a) (orderLarge _) n i
  apply (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Four.dy_pos _).le)).trans_lt
  apply (factorBound hi a q).hi.trans_lt
  exact lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num : (1:ℝ)<2)
    (by omega)) (downDy (L+a+l+29)).lo

theorem Budget.cellEvent (h : Budget m p t u w G q)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Opposite.Other v T numericRates (sieve u))
    (hg : FrontData v T numericRates s (2^m) g)
    (hc : RearData v T numericRates s (2^m) g c)
    (hn : n < r) (ha : Even (n+1)) (hi : i ≤ L) (hr : r ≤ 2^a)
    (hG : L+2*a+6 ≤ G) (hq : 3*L+5*a+l+62 ≤ q) (hw : a+8 ≤ 50*m) :
    ∀ᶠ j in (v : Filter ℕ),
      (T.switched (2^m) j).eval (cell (choice s) (choice (!s)) (width (2^m)) a n i) ≤
        cellCap L a l := by
  have hm := pairGe h.bulk
  have hp := he.rear s _ (at_step hm)
  have h₁ : Four.rankFactor n ≤ (r:ℝ) := by rw [Four.rankFactor];exact_mod_cast (show n+1 ≤ r from hn)
  have h₂ := (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 50) (change_pos hm).le)).trans (h.rankWidth hr hw)
  have ht := hc.family.exact hp.unit (change_pos hm) h₂ _ (probeCont (Speed.length i a))
  have hi' := h.cellPrice he ho hg hc hn ha hi hr hG hq
  filter_upwards [(ht.const_mul (factor n i)).eventually (gt_mem_nhds hi')] with j hj
  rw [cell,Row.smul]
  exact hj.le

#print axioms cellNN
#print axioms Budget.cellPrice
#print axioms Budget.cellEvent
end EHReflect.Resolution.Weighted
