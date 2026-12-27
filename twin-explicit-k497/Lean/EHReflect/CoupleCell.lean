import EHReflect.CoupleData

/-! Nonnegative cells use only the common moment control and the rank-specific family. -/
noncomputable section
namespace EHReflect.Resolution.Coupling
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Separate Weighted Geo

variable {m z I p G q L r a i n l : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {s : Bool} {c : Parts → ℝ}

theorem Core.probe (h : Core v T s m z G q a c)
    (hn : n < r) (ha : Even (n+1)) (hi : i ≤ L) (hr : r ≤ 2^a)
    (hG : L+2*a+6 ≤ G) :
    (∫ l, c l*Geo.probe (Speed.length i a) l ∂simplex n 1) ≤
      Four.dy q * (∫ l, Geo.probe (Speed.length i a) l ∂simplex n 1) := by
  have hM : 1 ≤ Speed.length i a := le_trans (by decide : 1 ≤ 2) (orderLarge _)
  apply probeComparison h.basic _ (gradeSuffices hn hM)
  intro l hl hp hw
  refine h.even (by omega) hp (by rw [hl];exact ha) ?_ (by omega)
  have hv := gradeBound hi hr hG
  exact ⟨le_rfl,Nat.cast_nonneg _,(show (grade l:ℝ) ≤ ((4*Speed.length i a*r:ℕ):ℝ)
    by exact_mod_cast hw).trans hv.hi⟩

theorem Core.cellPrice (h : Core v T s m z G q a c)
    (hn : n < r) (ha : Even (n+1)) (hi : i ≤ L) (hr : r ≤ 2^a)
    (hG : L+2*a+6 ≤ G) (hq : 3*L+5*a+l+62 ≤ q) :
    factor n i * (∫ z, c z*Geo.probe (Speed.length i a) z ∂simplex n 1) < cellCap L a l := by
  have hh := h.probe hn ha hi hr hG
  have h₁ := mul_le_mul_of_nonneg_left hh (factor_pos n i).le
  rw [mul_left_comm] at h₁
  have h₂ := massBound (M:=Speed.length i a) (orderLarge _) n i
  apply (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Four.dy_pos _).le)).trans_lt
  apply (factorBound hi a q).hi.trans_lt
  exact lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num : (1:ℝ)<2)
    (by omega)) (downDy (L+a+l+29)).lo

theorem Core.cellEvent (h : Core v T s m z G q a c)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (hm : 1 ≤ m) (hz : 1 ≤ z) (hrat : 50*z+2*I=64*m)
    (hn : n < r) (ha : Even (n+1)) (hi : i ≤ L) (hr : r ≤ 2^a)
    (hG : L+2*a+6 ≤ G) (hq : 3*L+5*a+l+62 ≤ q) (hw : a+8 ≤ 50*z) :
    ∀ᶠ j in (v : Filter ℕ),
      (T.switched (2^z) j).eval (cell (choice s) (choice (!s)) (width (2^m)) a n i) ≤
        cellCap L a l := by
  have hp := he.rear s _ (at_step (pairGe hz))
  obtain ⟨B,hf⟩ := h.family
  have h₁ : Four.rankFactor n ≤ (r:ℝ) := by rw [Four.rankFactor];exact_mod_cast (show n+1 ≤ r from hn)
  have h₂ := (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 50) (joint_pos hm hz).le)).trans (joint_rank hrat hr hw)
  have ht := hf.exact hp.unit (joint_pos hm hz) h₂ _ (probeCont (Speed.length i a))
  have hi' := h.cellPrice hn ha hi hr hG hq
  filter_upwards [(ht.const_mul (factor n i)).eventually (gt_mem_nhds hi')] with j hj
  rw [cell,Row.smul]
  exact hj.le


#print axioms Core.probe
#print axioms Core.cellPrice
#print axioms Core.cellEvent
end EHReflect.Resolution.Coupling
