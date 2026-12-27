import EHReflect.OppPolynomial

/-! A missing pair of side primes kills the singleton on the other forward column. -/
noncomputable section
namespace EHReflect.Resolution.Alternate
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo 

variable {v : Ultrafilter ℕ} {S : ℕ → ℕ} {m p : ℕ}

theorem absent (D : Board) (h : Bad D.X) :
    Holds (D.front false) (fun w => (last w).length ≠ 1) := by
  intro z hz hw h₁
  exact bad_noAC h (Board.good hz).central
    ⟨Board.front_prime hz hw,(Board.Y_one hz true).mp h₁⟩

structure Data (v : Ultrafilter ℕ) (S : ℕ → ℕ) (m : ℕ) (c : Parts → ℝ) : Prop where
  family : Family v (samples (fun i => (board (S i)).front false) last first
    (width (2^m)) (width (2^m))) (newRates.A / width (2^m)) c
  done : Completion c (common v S (width (2^m))) (width (2^m)) 0 newRates.A
  missing : c [1] = 0

theorem from_front (hp : 1 ≤ p) (he : EHAt (level (posIndex p)))
    (hs : Tendsto S v atTop) (hbad : ∀ i, Bad (S i)) (hm : 1 ≤ m)
    (hd : rad (posIndex p) ≤ width (2^m)) :
    ∃ c, Data v S m c := by
  have hX : ∀ᶠ i in (v : Filter ℕ), GoodBase (S i) := Eventually.of_forall fun i => (hbad i).1
  let b := width (2^m)
  have hb := width_pos (pairGe hm)
  have hu : b ≤ 1 := (width_tiny (pairGe hm)).trans (by norm_num)
  let o := Mode.direct false
  have ho : o.Allowed := trivial
  have hh : EHAt (stride (b+o.loss)) :=
    supported (indexGe hp) he (hd.trans (le_add_of_nonneg_right ho.loss_nonneg))
  have h₁ := flip_rank_upper hh ho planCosts.hcap hs hX hb hu planCosts.cap_le
  have hl : b+o.loss < 1/12 := by
    change width (2^m)+0 < 1/12
    linarith only [width_tiny (pairGe hm)]
  have h₂ := flipped_powers hh hs hX planCosts.hcap planCosts.htwo planCosts.hthree
    planCosts.two_le planCosts.three_le ho hb hl
  have hh' : 0 < b+o.loss := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  have h₃ := planCosts.mean_bound hs hb hu
  obtain ⟨c,hf,hc⟩ := fixed_density hh' h₃ reverseFacing
    (Eventually.of_forall (fun i => Board.front_pos (board (S i)) false))
    (Board.front_other (E:=fun i => board (S i)) hs false)
    (Eventually.of_forall (fun i => Board.ordered_other (board (S i)) false)) h₁ h₂
  have hx := hf.noFirst (Eventually.of_forall fun i => absent _ (hbad i))
  change Family v (samples (fun i => (board (S i)).front false) last first b (b+0))
    (newRates.A/b) c at hf
  rw [add_zero] at hf
  exact ⟨c,hf,hc,hx⟩

#print axioms absent
#print axioms from_front

end EHReflect.Resolution.Alternate
