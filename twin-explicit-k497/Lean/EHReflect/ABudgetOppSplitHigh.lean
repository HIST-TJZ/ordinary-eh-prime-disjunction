import EHReflect.ABudgetOppSplitTail
import EHReflect.ABudgetFlipFront
import EHReflect.OppEvents
noncomputable section
namespace EHReflect.Resolution.ABudgetOppSplit
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open Path Short Moments Weighted Separate Leibniz Geo
open ABudgetFlip (Data)
open ABudgetRateHalf (amount)
open Alternate (item oddRanks test test_nn)

def highRanks (a s : ℕ) := (oddRanks a).filter fun n => 2^s ≤ n
def highTests (m L a s : ℕ) (z : Pair) : ℝ := ∑ n ∈ highRanks a s, test m L a n z
def highBill (L a s : ℕ) (c : Parts → ℝ) : ℝ := 64*∑ n ∈ highRanks a s, item L a n c

theorem highTests_nn (m L a s : ℕ) (z : Pair) : 0 ≤ highTests m L a s z :=
  sum_nonneg fun n _ => test_nn m L a n z

variable {m L a s : ℕ} {v : Ultrafilter ℕ} {S : ℕ → ℕ} {c : Parts → ℝ}
theorem high_item (h : Data v S m c) (n : ℕ) :
    item L a n c ≤ (amount/Path.width (2^m)) *
      (((2:ℝ)^(n+1)/(n+1).factorial)*(∫ t, Geo.probe (Speed.length L a) t ∂simplex n 1)) := by
  let M := Speed.length L a
  have ht := continuous_STest (probeCont M) (n+1)
  have h₁ := ((h.done.basic (n+1)).mul ht).integrable (s:=1) le_rfl
  have hh : (∫ t, c t * Geo.probe M t ∂simplex n 1) ≤
      (amount/Path.width (2^m))*(∫ t, Geo.probe M t ∂simplex n 1) := by
    rw [← integral_const_mul]
    apply integral_mono_ae h₁ ((ht.integrable (s:=1) le_rfl).const_mul _)
    filter_upwards [simplex_ae n 1] with t ht'
    exact mul_le_mul_of_nonneg_right (h.family.bounds t).2 (probeNN M t ht'.2.1)
  unfold item
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

theorem high_amount (hm : 1≤m) (h : Data v S m c)
    (hpay : 6+20+64*m+8+5*(L+a+4)+5 ≤ 2^s) :
    highBill L a s c ≤ 1/32 := by
  let M := Speed.length L a
  let H := fun n : ℕ => ((2:ℝ)^(n+1)/(n+1).factorial)*(∫ t, Geo.probe M t ∂simplex n 1)
  have hH (n : ℕ) : 0≤H n := by
    apply mul_nonneg (by positivity)
    apply integral_nonneg_of_ae
    filter_upwards [simplex_ae n 1] with t ht
    exact probeNN M t ht.2.1
  have hsub : highRanks a s ⊆ (range (2^a)).filter (fun n => 2^s≤n) := by
    intro n hn
    obtain ⟨hn,hs⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,hs⟩
  have hb : 0≤amount/Path.width (2^m) := div_nonneg (by unfold amount; positivity) (width_pos (pairGe hm)).le
  have he : ∑ n ∈ highRanks a s, item L a n c ≤
      (amount/Path.width (2^m))*(Four.dy (2^s)*(162*(M:ℝ)^5)) := by
    calc
      _ ≤ ∑ n ∈ highRanks a s, (amount/Path.width (2^m))*H n := sum_le_sum fun n _ => high_item h n
      _ = (amount/Path.width (2^m))*(∑ n ∈ highRanks a s, H n) := by rw [← mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hH n)).trans
          (sum_high (orderLarge _) _ _)) hb
  unfold highBill
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 64)).trans
  have hA : Up 2 amount 20 := by constructor <;> norm_num [amount]
  have hu := (up2 64 6 (by norm_num) (by norm_num)).mul
    ((hA.div (Weighted.deep m)).mul ((upDy (2^s)).mul
      ((up2 162 8 (by norm_num) (by norm_num)).mul ((orderBound (L+a+2)).pow 5))))
  exact hu.le (show Down 2 (1/32) (-5) by constructor <;> norm_num)
    (by norm_num only [Nat.cast_ofNat];omega)
#print axioms high_item
#print axioms high_amount
end EHReflect.Resolution.ABudgetOppSplit
