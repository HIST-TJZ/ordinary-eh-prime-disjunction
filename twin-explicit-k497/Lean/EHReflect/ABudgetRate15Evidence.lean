import EHReflect.ABudgetRate15Width

/-! Recover the complete board evidence with the new power constant, retaining the original tail bounds. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetRate15
open ShortShift (exchanged_rank)
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Moments SizedLimit Leibniz
open ABudgetRate15Base (curvature fraction part_pos part_paid reverse_low leadingRate scale shieldRate)
open Path Opposite Weighted Separate

variable {n : ℕ} {u : Ultrafilter ℕ} {S : ℕ → ℕ} {b : ℝ}
theorem fixed_boards (hn : 64 ≤ n) (he : EHAt (level n))
    (hS : Tendsto S u atTop) (bad : ∀ i, Bad (S i)) :
    Evidence u prices (rad n) (reflectTables u S) := by
  have hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i) := Eventually.of_forall fun i => (bad i).1
  let E := fun i => board (S i)
  have hb : ∀ i, Bad (E i).X := bad
  have ht : Tendsto (fun i => (E i).X) u atTop := hS
  have hf := width_terms hn he hS hX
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
    exact third_charge planCosts (supported hn he hd) hS hX s hm hρ hρ'
  · intro j k hd m hm hu
    have hw : edge j k ≤ (Four.width j + Four.width k)/4 := by
      linarith only [edge_pos j k,edge_first j k,edge_last j k]
    exact mixed_at_level j k (supported hn he (hd.trans hw)) hS hX
      (band_pos hm.1) (band_limit hm.1) (hu.trans hw)
  · intro j k hd m hm hu J
    exact pair_charge planCosts j k (supported hn he hd) hS hX hm hu J

set_option maxHeartbeats 1000000 in
theorem otherRows (hn : 64 ≤ n) (he : EHAt (level n))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    (hb : 0 < b) (hb' : b ≤ 1) (hd : rad n ≤ b) :
    Other u (reflectTables u S) prices b := by
  intro t
  have ho : (Mode.direct t).Allowed := trivial
  have hδ := hd.trans (le_add_of_nonneg_right ho.loss_nonneg)
  have h := exchanged_rank (o:=.direct t) (b:=b) (supported hn he hδ) ho Sharp.guardEventually hS hX hb hb' allowed
  exact h


variable {m z p : ℕ} {v : Ultrafilter ℕ}

theorem rear {S : ℕ → ℕ} (hp : 1 ≤ p)
    (hl : EHAt (level (posIndex p))) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ), GoodBase (S i)) (s : Bool)
    (hm : 1 ≤ m) (hz : 1 ≤ z) (hd : rad (posIndex p) ≤ width (2^m)) :
    let T := reflectTables v S
    Fixed v (T.switched (2^z)) (choice s) (choice (!s)) (width (2^m)) (2*band (2^z))
        (T.mean (2^m)) prices.A ∧
    ∀ᶠ i in (v : Filter ℕ), linked (T.forward s i) (T.switched (2^z) i) (choice s) (choice (!s))
      (width (2^m)) (band (2^z)) := by
  intro T
  have hz' := pairGe hz
  constructor
  · exact width_terms (indexGe hp) hl hS hX (.reverse s (band (2^z)))
      ⟨band_pos hz',band_limit hz'⟩ (width_pos (pairGe hm))
      (by change joint m z < 1/12;rw [joint];linarith only [width_tiny (pairGe hm),band_tiny hz']) hd
  · exact Eventually.of_forall fun i =>
      (board (S i)).exact_link s _ (band_pos hz') (band_limit hz')


#print axioms fixed_boards
#print axioms otherRows
#print axioms rear

end EHReflect.Resolution.ABudgetRate15
