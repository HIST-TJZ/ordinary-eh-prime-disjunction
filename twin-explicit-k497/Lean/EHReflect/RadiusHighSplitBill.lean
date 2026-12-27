import EHReflect.RadiusHighSplit
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Set Finset Limit Arithmetic Path Four Mirror Tilt Tower

def splitPrice (ρ : ℝ) (r : ℕ) : ℝ :=
  2*splitGuard*(1/3:ℝ)^r * total Sharp.allowance ρ (ρ/400) 12 +
    Four.dy r * total Sharp.allowance (max ρ splitGuard) (ρ/400) 8

theorem splitHigh_estimate {β : Type*} {v : Ultrafilter ℕ} {T : Tables β} {cst : Rates}
    {δ ρ : ℝ} {m : ℕ} (he : Evidence v cst δ T) (s : Bool)
    (hm : 2≤m) (hρ : 0<ρ) (hρ' : ρ≤1)
    (ht : UpperRanks v (T.switched m) (choice s) (choice (!s)) (ρ/400) (2*Path.band m) Sharp.allowance)
    (hb : 2*Path.band m≤ρ/400) (r : ℕ) :
    ∀ᶠ i in (v : Filter ℕ), (T.switched m i).eval (splitHigh ρ r (choice s) (choice (!s)))≤splitPrice ρ r := by
  have hp := he.rear s m (at_step hm)
  have hy : 0<ρ/400 := by positivity
  have hz : 0<ρ/400+2*Path.band m := by have := Path.band_pos hm;positivity
  have hw : ρ/400+2*Path.band m≤ρ/200 := by linarith only [hb]
  have hma : 0<max ρ splitGuard := hρ.trans_le (le_max_left _ _)
  have hma' : max ρ splitGuard≤1 := max_le hρ' (by norm_num [splitGuard,Four.dy])
  have hmw : ρ/400+2*Path.band m≤max ρ splitGuard/200 := hw.trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))
  filter_upwards [exponential ht hp.unit hp.pos (choice_facing s)
    Sharp.allowNN hy (by linarith) hz hρ hρ' hw 12,
    exponential ht hp.unit hp.pos (choice_facing s)
    Sharp.allowNN hy (by linarith) hz hma hma' hmw 8] with i h1 h2
  rw [splitHigh,Row.add,Row.smul,Row.smul,splitPrice]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by unfold splitGuard; have := Four.dy_pos 48; positivity))
    (mul_le_mul_of_nonneg_left h2 (Four.dy_pos _).le)

theorem splitPrice512 {ρ : ℝ} {L : ℕ} (hρ : Down 2 ρ (-L)) (hL : L≤63) :
    splitPrice ρ 512≤1/256 := by
  have h := ((upDy 63).le (hρ.lower (show -(63:ℤ)≤-(L:ℤ) by omega)) (by norm_num))
  have hρp := hρ.pos
  have hb : Sharp.allowance/(ρ/400)≤6800*(2:ℝ)^63 := by
    have h0 : Four.dy 63/400≤ρ/400 := div_le_div_of_nonneg_right h (by norm_num)
    exact (div_le_div_of_nonneg_left Sharp.allowNN (by exact div_pos (Four.dy_pos 63) (by norm_num) : 0<Four.dy 63/400) h0).trans_eq
      (by norm_num [Sharp.allowance,Four.dy])
  have hc : 1/(ρ/2)≤(2:ℝ)^64 := by
    have h0 : Four.dy 63/2≤ρ/2 := div_le_div_of_nonneg_right h (by norm_num)
    exact (one_div_le_one_div_of_le (by exact div_pos (Four.dy_pos 63) (by norm_num) : 0<Four.dy 63/2) h0).trans_eq (by norm_num [Four.dy])
  have hd : 1/(max ρ splitGuard/2)≤(2:ℝ)^49 := by
    have h0 := div_le_div_of_nonneg_right (le_max_right ρ splitGuard) (by norm_num : (0:ℝ)≤2)
    exact (one_div_le_one_div_of_le (by norm_num [splitGuard,Four.dy]) h0).trans_eq (by norm_num [splitGuard,Four.dy])
  have ht1 : total Sharp.allowance ρ (ρ/400) 12≤
      (6800*(2:ℝ)^63)*(12*((2:ℝ)^64)^12)+1 := by
    unfold total
    norm_num only [Nat.cast_ofNat]
    have hp : (1/(ρ/2))^12≤((2:ℝ)^64)^12 := pow_le_pow_left₀ (by positivity) hc 12
    have hq := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤12)
    convert add_le_add_right (mul_le_mul hb hq (by positivity : 0≤(12:ℝ)*(1/(ρ/2))^12) (by positivity)) 1 using 1 <;> norm_num
  have ht2 : total Sharp.allowance (max ρ splitGuard) (ρ/400) 8≤
      (6800*(2:ℝ)^63)*(8*((2:ℝ)^49)^8)+1 := by
    unfold total
    norm_num only [Nat.cast_ofNat]
    have hp : (1/(max ρ splitGuard/2))^8≤((2:ℝ)^49)^8 := pow_le_pow_left₀ (by positivity) hd 8
    have hq := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤8)
    convert add_le_add_right (mul_le_mul hb hq (by positivity : 0≤(8:ℝ)*(1/(max ρ splitGuard/2))^8) (by positivity)) 1 using 1 <;> norm_num
  unfold splitPrice
  exact (add_le_add (mul_le_mul_of_nonneg_left ht1 (by norm_num [splitGuard,Four.dy]))
    (mul_le_mul_of_nonneg_left ht2 (Four.dy_pos _).le)).trans (by norm_num [splitGuard,Four.dy])
#print axioms splitHigh_estimate
#print axioms splitPrice512
end EHReflect.Resolution.Radius
