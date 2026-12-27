import EHReflect.SeparateCell

/-! The price per direction is independent of the origin of the moment estimate. -/
noncomputable section
namespace EHReflect.Resolution.Separate
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted

structure Shape (m z I G q L r a l : ℕ) : Prop where
  bulk : 1 ≤ m
  window : 1 ≤ z
  ratio : 50*z+2*I=64*m
  high : 9*L+31 ≤ r
  bits : r ≤ 2^a
  count : L+1 ≤ 2^l
  degree : L+2*a+6 ≤ G
  fee : 3*L+5*a+l+62 ≤ q
  rankLimit : a+8 ≤ 50*z
  rough : L+10 ≤ 50*z

variable {p m z I G q L r a l : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {F : ℝ → ℝ} {ρ : ℝ}

theorem Shape.squarePaid (h : Shape m z I G q L r a l)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Both v T m z G q)
    (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1) (s : Bool) (hF : Regular F) :
    ∀ᶠ j in (v : Filter ℕ),
      price L * (T.switched (2^z) j).eval (cut ρ r (choice s) F) ≤ 1/16 := by
  have hm := pairGe h.bulk
  obtain ⟨c,hc⟩ := ho s
  have hp := he.rear s _ (at_step (pairGe h.window))
  have hb := roughBand hρ h.rough
  have h₀ : width (2^m) ≤ ρ := by
    linarith only [liftWidth h.ratio h.window,hb,hρ.pos]
  have hv : ∀ᶠ j in (v : Filter ℕ), ∀ b ∈ mesh r L,
      (T.switched (2^z) j).eval (cell (choice s) (choice (!s)) (width (2^m)) a b.1 b.2)
        ≤ cellCap L a l := by
    apply (eventually_all_finset _).mpr
    intro b hb
    obtain ⟨hn,hi⟩ := mem_product.mp hb
    obtain ⟨hn,ha⟩ := mem_filter.mp hn
    exact hc.cellEvent he h.bulk h.window h.ratio (mem_range.mp hn) ha
      (Nat.le_of_lt_succ (mem_range.mp hi)) h.bits h.degree h.fee h.rankLimit
  filter_upwards [hp.pos,hp.unit (1/2) (by norm_num),hv] with j hj hs hv'
  exact collectCost hF (choice_facing s) hρ hρ' (width_pos hm) h₀ h.bits h.count hj hs hv'

#print axioms Shape.squarePaid
end EHReflect.Resolution.Separate
