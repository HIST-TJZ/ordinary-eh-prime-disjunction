import EHReflect.OneMoment
import EHReflect.OneTail

/-! A sequence of genuine finite reflected boards, restricted to
widths above one resolution. The hypothesis now has a single level. -/
noncomputable section
namespace EHReflect.Resolution
open Short Limit Filter Topology Arithmetic Path

variable {n : ℕ} {u : Ultrafilter ℕ} {S : ℕ → ℕ} (c : Costs)

theorem at_width (hn : 64 ≤ n) (he : EHAt (level n)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i)) (o : Mode) (ho : o.Allowed)
    {b : ℝ} (hb : 0 < b) (hl : b+o.loss < 1/12) (hd : rad n ≤ b) :
    Fixed u (fun i => o.row (board (S i))) o.a o.c b o.loss
      (common u S b) c.rates.A := by
  have hb' : b ≤ 1 := by linarith only [hl,ho.loss_nonneg]
  have hh := supported hn he (hd.trans (le_add_of_nonneg_right ho.loss_nonneg))
  exact ⟨c.mean_bound hS hb hb',
    rank_upper_at_level hh ho c.hcap hS hX hb hb' c.cap_le,
    powers_at_level hh hS hX c.hcap c.htwo c.hthree c.two_le c.three_le ho hb hl⟩

def reflectTables (u : Ultrafilter ℕ) (S : ℕ → ℕ) : Tables Label where
  forward := Board.forwards (fun i => board (S i))
  switched := fun m i => (board (S i)).switched (band m)
  mean := common u S ∘ width

theorem from_boards (hn : 64 ≤ n) (he : EHAt (level n))
    (hS : Tendsto S u atTop) (bad : ∀ i, Bad (S i)) :
    Evidence u c.rates (rad n) (reflectTables u S) := by
  have hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i) := Eventually.of_forall fun i => (bad i).1
  let E := fun i => board (S i)
  have hb : ∀ i, Bad (E i).X := bad
  have ht : Tendsto (fun i => (E i).X) u atTop := hS
  have hf := at_width c hn he hS hX
  constructor
  · exact Board.front_basic ht
  · exact Board.front_other ht
  · exact fun s => Eventually.of_forall fun i => Board.absent (hb i) s
  · exact fun s _ hm => Board.switch_basic ht s (band_pos hm.1) (band_limit hm.1)
  · exact fun _ _ => Eventually.of_forall fun i => Board.noPair (hb i) _
  · exact fun s _ hm => Eventually.of_forall fun i =>
      (E i).exact_link s _ (band_pos hm.1) (band_limit hm.1)
  · intro s m hm hd
    exact hf (.direct s) trivial (width_pos hm.1) (by simpa [Mode.loss] using hm.small) hd
  · intro s m hm hd
    exact hf (.reverse s (band m)) ⟨band_pos hm.1,band_limit hm.1⟩ (width_pos hm.1) hm.2 hd
  · intro s m hm b h₁ hd hl
    exact (hf (.reverse s (band m)) ⟨band_pos hm.1,band_limit hm.1⟩ h₁ hl hd).upper
  · intro hd s m hm ρ hρ hρ'
    exact third_charge c (supported hn he hd) hS hX s hm hρ hρ'
  · intro j k hd m hm hu
    have hw : edge j k ≤ (Four.width j + Four.width k)/4 := by
      linarith only [edge_pos j k,edge_first j k,edge_last j k]
    exact mixed_at_level j k (supported hn he (hd.trans hw)) hS hX
      (band_pos hm.1) (band_limit hm.1) (hu.trans hw)
  · intro j k hd m hm hu J
    exact pair_charge c j k (supported hn he hd) hS hX hm hu J

#print axioms from_boards
end EHReflect.Resolution
