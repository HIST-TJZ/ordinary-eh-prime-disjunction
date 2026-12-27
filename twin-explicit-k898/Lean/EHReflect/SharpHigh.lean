import EHReflect.SharpOpen
import EHReflect.TiltPrices

/-! Both large-rank terms use the small marginal constant. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four Tilt Tower Path Mirror

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {a c : Pair → Parts} {ρ A δ : ℝ} {r m L : ℕ} {T : Tables β}

theorem high_estimate {cst : Rates} (he : Evidence u cst δ T) (s : Bool)
    (hm : 2 ≤ m) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (ht : UpperRanks u (T.switched m) (choice s) (choice (!s))
      (ρ/400) (2*Path.band m) Sharp.allowance)
    (hb : 2*Path.band m ≤ ρ/400) (r : ℕ) :
    ∀ᶠ i in (u : Filter ℕ),
      (T.switched m i).eval (high ρ r (choice s) (choice (!s))) ≤ priceHigh Sharp.allowance ρ r := by
  have hp := he.rear s m (at_step hm)
  have hy : 0 < ρ/400 := by positivity
  have hz : 0 < ρ/400+2*Path.band m := by have := Path.band_pos hm; positivity
  have hw : ρ/400+2*Path.band m ≤ ρ/200 := by linarith only [hb]
  filter_upwards [exponential ht hp.unit hp.pos (choice_facing s)
    Sharp.allowNN hy (by linarith only [hρ']) hz hρ hρ' hw 8] with i hi
  rw [high,Row.smul]
  exact mul_le_mul_of_nonneg_left hi (dy_pos r).le

theorem highNumeric (h : Down 2 ρ (-L)) (hr : 9*L+31 ≤ r) :
    priceHigh Sharp.allowance ρ r ≤ 1/16 := by
  have hA := up2 Sharp.allowance 5 Sharp.allowNN (by norm_num [Sharp.allowance])
  have hb := h.div (up2 400 9 (by norm_num) (by norm_num)) (by norm_num)
  have hu := h.div (upBase le_rfl) (by norm_num)
  have hv := ((upOne (le_refl (2:ℝ))).div hu).pow 8
  have hc := (up2 8 3 (by norm_num) (by norm_num)).mul hv
  have hh : Up 2 (Tilt.total Sharp.allowance ρ (ρ/400) 8) (9*(L:ℤ)+27) := by
    unfold Tilt.total
    rw [Nat.cast_ofNat]
    exact (((hA.div hb).mul hc).add (upOne le_rfl)).raise (by omega)
  exact (((upDy r).mul hh).raise (by omega : -(r:ℤ)+(9*L+27) ≤ -4)).hi.trans (by norm_num)


#print axioms high_estimate
#print axioms highNumeric
end EHReflect.Resolution.Sharp
