import EHReflect.OppEvents
import EHReflect.OppWindow

/-! Pay the unweighted value on every retained odd list, even when the list contains the maximal permitted number of parts. -/
noncomputable section
namespace EHReflect.Resolution.Alternate
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo 

variable {m L a G q : ℕ} {ρ : ℝ}

theorem rankCap (hρ : Down 2 ρ (-L)) (ha : L+1 ≤ a) (z : Pair)
    (hz : ρ ≤ least (last z)) (hs : |(last z).sum-1| ≤ 1) :
    (last z).length ≤ (2:ℕ)^a := by
  have h := min_sum ((least_ge (Four.dy_le L)).mp (((upDy L).le hρ le_rfl).trans hz))
  have ht : (↑(last z).length:ℝ) * Four.dy L ≤ 2 := by
    linarith only [h,(abs_le.mp hs).2]
  have hp := Four.dy_pos L
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_right _ hp
  apply ht.trans
  rw [Nat.cast_pow,Nat.cast_ofNat,Four.dy,one_div,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) ha

theorem pays (b : Budget m L a G q) (hρ : Down 2 ρ (-L)) (z : Pair)
    (hz : ρ ≤ least (last z)) (hs : |(last z).sum-1| ≤ 1)
    (ho : Odd (last z).length)
    (hf : Path.width (2^m) ≤ least (first z)) :
    (2:ℝ)^(last z).length ≤ 2 * tests m L a z := by
  have ht := rankCap hρ b.capacity z hz hs
  have hp := (reverseFacing z).1
  have hl := (least_ge (Four.dy_le L)).mp (((upDy L).le hρ le_rfl).trans hz)
  have hu := Speed.lengthCovers (downDy L) (le_refl (2^a:ℕ))
  have hh := Speed.probeStrong (r:=2^a) (M:=Speed.length L a) (by positivity)
    (orderOdd _) hp ht (fun t he => hu.trans (mul_le_mul_of_nonneg_left
      ((half_le_self (Four.dy_pos L).le).trans (hl _ he)) (Nat.cast_nonneg _)))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show (last z).length ≠ 0 by obtain ⟨t,ht'⟩ := ho; omega)
  rw [hn] at ho ht ⊢
  have hi : n ∈ oddRanks a := mem_filter.mpr ⟨mem_range.mpr ht,ho⟩
  have he : test m L a n z ≤ tests m L a z := single_le_sum
    (fun i _ => test_nn m L a i z) hi
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  have hm := pairGe b.main
  have hk := (width_tiny hm).trans (show (1:ℝ)/256 ≤ 1 by norm_num)
  rw [test,Pi.smul_apply,smul_eq_mul,marked,if_pos hn,
    square_rough (Path.width_pos hm) hk hf,mul_one]
  conv_rhs => arg 2; rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [Nat.succ_eq_add_one]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^(n+1))]

#print axioms rankCap
#print axioms pays

end EHReflect.Resolution.Alternate
