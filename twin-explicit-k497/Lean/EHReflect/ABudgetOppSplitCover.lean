import EHReflect.ABudgetOppSplitHighLimit
import EHReflect.OppCover
import EHReflect.OppWindow

/-! Pay the unweighted value on every retained odd list, even when the list contains the maximal permitted number of parts. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetOppSplit
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo
open Alternate (rankCap oddRanks test tests test_nn) 

variable {m L a s G q : ℕ} {ρ : ℝ}

theorem pay_at (hm : 1≤m) (hρ : Down 2 ρ (-L)) (z : Pair)
    (hz : ρ ≤ least (last z)) 
    (ht : (last z).length ≤ (2:ℕ)^a)
    (hf : Path.width (2^m) ≤ least (first z)) :
    ∀ n : ℕ, (last z).length = n+1 → (2:ℝ)^(last z).length ≤ 2 * test m L a n z := by
  have hp := (reverseFacing z).1
  have hl := (least_ge (Four.dy_le L)).mp (((upDy L).le hρ le_rfl).trans hz)
  have hu := Speed.lengthCovers (downDy L) (le_refl (2^a:ℕ))
  have hh := Speed.probeStrong (r:=2^a) (M:=Speed.length L a) (by positivity)
    (orderOdd _) hp ht (fun t he => hu.trans (mul_le_mul_of_nonneg_left
      ((half_le_self (Four.dy_pos L).le).trans (hl _ he)) (Nat.cast_nonneg _)))
  intro n hn
  rw [hn] at ht ⊢
  have hm := pairGe hm
  have hk := (width_tiny hm).trans (show (1:ℝ)/256 ≤ 1 by norm_num)
  rw [test,Pi.smul_apply,smul_eq_mul,marked,if_pos hn,
    square_rough (Path.width_pos hm) hk hf,mul_one]
  conv_rhs => arg 2; rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^(n+1))]

theorem pays (b : Budget m L s G q) (hcapacity : L+1 ≤ a) (hρ : Down 2 ρ (-L)) (z : Pair)
    (hz : ρ ≤ least (last z)) (hs : |(last z).sum-1| ≤ 1)
    (ho : Odd (last z).length) (hf : Path.width (2^m) ≤ least (first z)) :
    (2:ℝ)^(last z).length ≤ 2 * (tests m L s z + highTests m L a s z) := by
  have ht := rankCap hρ hcapacity z hz hs
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show (last z).length ≠ 0 by obtain ⟨t,ht'⟩ := ho; omega)
  by_cases hlow : (last z).length ≤ 2^s
  · have hh := pay_at b.main hρ z hz hlow hf n hn
    have hi : n ∈ oddRanks s := mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa only [hn,Nat.succ_eq_add_one] using ho⟩
    have he : test m L s n z ≤ tests m L s z := single_le_sum (fun i _ => test_nn m L s i z) hi
    exact hh.trans (mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_right (highTests_nn m L a s z))) (by norm_num))
  · have hh := pay_at b.main hρ z hz ht hf n hn
    have hi : n ∈ highRanks a s := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa only [hn,Nat.succ_eq_add_one] using ho⟩,by omega⟩
    have he : test m L a n z ≤ highTests m L a s z := single_le_sum (fun i _ => test_nn m L a i z) hi
    exact hh.trans (mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_left (Alternate.tests_nn m L s z))) (by norm_num))
#print axioms pay_at
#print axioms pays

end EHReflect.Resolution.ABudgetOppSplit
