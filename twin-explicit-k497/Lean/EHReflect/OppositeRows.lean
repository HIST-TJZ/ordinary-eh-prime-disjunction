import EHReflect.FlipRank

/-! The opposite rank bound is proved on the same arithmetic forward rows, using precisely the same prime level. -/
noncomputable section
namespace EHReflect.Resolution.Opposite
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments

variable {β : Type*} {u : Ultrafilter ℕ} {S : ℕ → ℕ}
    {b δ τ : ℝ} {n m : ℕ} {T : Tables β} {s : Bool} {r : Rates}

def Other (u : Ultrafilter ℕ) (T : Tables β) (r : Rates) (b : ℝ) : Prop :=
  ∀ s, UpperRanks u (T.forward s) last first b 0 r.A

set_option maxHeartbeats 1000000 in
theorem otherFromBoards (c : Costs) (hn : 64 ≤ n) (he : EHAt (level n))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    (hb : 0 < b) (hb' : b ≤ 1) (hd : rad n ≤ b) :
    Other u (reflectTables u S) c.rates b := by
  intro t
  have ho : (Mode.direct t).Allowed := trivial
  have hδ := hd.trans (le_add_of_nonneg_right ho.loss_nonneg)
  have h := flip_rank_upper (o:=.direct t) (b:=b) (supported hn he hδ) ho c.hcap hS hX hb hb' c.cap_le
  exact h

theorem oppositeMoment (he : Evidence u r δ T) (ho : Other u T r b)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hb : 0 < b) (hu : b ≤ τ/200) (s : Bool) :
    ∀ᶠ i in (u : Filter ℕ), (T.forward s i).eval (Tilt.moment τ b last first 16) ≤
      Tilt.total r.A τ b 16 := by
  have hw := he.front s
  exact exponential (ho s) (he.other s) hw.pos reverseFacing
    r.nn hb (by linarith only [hτ',hu]) (by linarith only [hb])
    hτ hτ' (by linarith only [hu]) 16

theorem frontWide (he : Evidence u r δ T) (hm : 2 ≤ m)
    (hd : δ ≤ width m) (s : Bool) :
    ∀ᶠ i in (u : Filter ℕ),
      (T.forward s i).eval (marked first last (width m) 2 (fun _ => 1)) ≤ r.A/width m+1 := by
  have h := (he.forward_fixed s m (at_step hm) hd).upper 2
  have hd' : 50*(width m+0)*Four.rankFactor 2 ≤ 1 := by rw [add_zero]; exact at_three hm
  have hu := h.exact (he.front s).unit (by simpa only [add_zero] using width_pos hm) hd'
    (fun _ => 1) continuous_const (fun _ => zero_le_one) 1 one_pos
  have hi : (∫ _l, (1:ℝ) ∂simplex 2 1) ≤ 1 := by
    simpa only [integral_const,smul_eq_mul,mul_one] using simplex_mass_le 2 1
  filter_upwards [hu] with i hh
  exact hh.trans (add_le_add_right
    (mul_le_of_le_one_right (div_nonneg r.nn (width_pos hm).le) hi) 1)

#print axioms otherFromBoards
#print axioms oppositeMoment
#print axioms frontWide

end EHReflect.Resolution.Opposite
