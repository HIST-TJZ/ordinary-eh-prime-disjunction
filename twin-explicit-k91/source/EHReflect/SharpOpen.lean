import EHReflect.SharpCollect

/-! A uniform guard with constant 101/50 and a rank estimate with constant 17. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Path

def allowance : ℝ := 17

theorem allowNN : 0 ≤ allowance := by norm_num [allowance]

theorem priced : 4*((101:ℝ)/50)^2 ≤ allowance := by norm_num [allowance]

theorem guardEventually : ∀ᶠ X in atTop, SizedLimit.Guard X (101/50) := by
  filter_upwards [window_eventual,
    pre_log_top.eventually (eventually_ge_atTop (1320000*transitionPrice 6))] with X hw hv
  refine ⟨by norm_num,?_⟩
  intro b hb
  rw [shield_norm]
  have hn := hw.D_pos
  have hl := hw.log_pos
  have hx : b*Real.log X ≤ Real.log X := mul_le_of_le_one_left hl.le hb.le
  have h₀ := hb.pos
  have he := square hw hb.large hx hb.pre_le base_ends (base_numeric 6) base_zero base_neg base_le
    (by linarith only [hv,hb.pre_le])
  refine ⟨mul_nonneg (factor_pos hw).le (Short.square_nn (prime_large _ _) _ _),?_⟩
  rw [paired,factor,div_mul_eq_mul_div,div_le_div_iff₀ hn h₀]
  convert he using 1
  ring

variable {n m : ℕ} {S : ℕ → ℕ} {u : Ultrafilter ℕ} {ρ : ℝ}

theorem switchedRanks (hn : 64 ≤ n) (he : EHAt (level n))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    (hm : 2 ≤ m) (s : Bool) {b : ℝ} (hb : 0 < b) (hd : rad n ≤ b)
    (ht : b+2*band m < 1/12) :
    UpperRanks u ((reflectTables u S).switched m) (choice s) (choice (!s)) b
      (2*band m) allowance := by
  have hδ := hd.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (band_pos hm).le))
  exact SizedLimit.rank_upper_at_level (o:=.reverse s (band m)) (supported hn he hδ)
    ⟨band_pos hm,band_limit hm⟩ guardEventually hS hX hb
    (by linarith only [ht,band_pos hm]) priced

theorem projection (hn : 64 ≤ n) (he : EHAt (level n))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    (hv : Evidence u numericRates (rad n) (reflectTables u S))
    (hm : Step m) (hρ' : ρ ≤ 1) (hd : rad n ≤ ρ/400)
    (hb : 2*band m ≤ ρ/400) (s : Bool) :
    OpenRows u (fun i => trim ρ ((reflectTables u S).switched m i))
      (choice s) (choice (!s)) (200*allowance) := by
  have hh := hv.rear s m hm
  have hu := trim_upper hρ' (mul_pos (by norm_num : (0:ℝ) < 2) (band_pos hm.1))
    hb allowNN (choice_facing s) hh.pos hh.unit
    (fun b hd' hh => switchedRanks hn he hS hX hm.1 s
      ((mul_pos (by norm_num) (band_pos hm.1)).trans_le (hb.trans hd')) (hd.trans hd') hh)
  exact hu.openRows allowNN (choice_facing s) (hh.pos.mono fun _ hi => trim_pos ρ hi)
    (trim_unit ρ hh.unit)


#print axioms guardEventually
#print axioms priced
#print axioms switchedRanks
#print axioms projection
end EHReflect.Resolution.Sharp
