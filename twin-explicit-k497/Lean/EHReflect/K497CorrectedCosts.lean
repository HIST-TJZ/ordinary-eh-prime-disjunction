import EHReflect.K497CorrectedProfile
noncomputable section
namespace EHReflect.Resolution.K497
open Grid Leibniz Set Finset MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 3000
def corrNat (s : Bool) (k : ℕ) : ℕ :=
  ∑ i∈range k,vecNat s (i+1) 2*2^(49*(k-(i+1)))
theorem corrNat_eq (s : Bool) (k : ℕ) :
    (∑ i∈range k,vecV s (i+1) 2)= (corrNat s k:ℝ)/2^(2+49*k) := by
  unfold corrNat
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  have he : 2+49*k=2+49*(i+1)+49*(k-(i+1)) := by
    have := mem_range.mp hi
    omega
  rw [vecV,he,pow_add]
  field_simp
  rw [pow_add,pow_add];ring
theorem broad_corr_nat : corrNat false 9*1000≤7*2^(2+49*9) := by decide +kernel
theorem reflect_corr_nat : corrNat true 10*1000≤201*2^(2+49*10) := by decide +kernel
theorem broad_corr_price : (∑ i∈range 9,vecV false (i+1) 2)≤(7:ℝ)/1000 := by
  rw [corrNat_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast broad_corr_nat
theorem reflect_corr_price : (∑ i∈range 10,vecV true (i+1) 2)≤(201:ℝ)/1000 := by
  rw [corrNat_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast reflect_corr_nat
theorem broad_corr_error {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |D 2 (corrFn D497 10 broad) x-D 2 broad x|≤7/1000 :=
  (corrD2_error false (k:=9) (by decide) hx).trans broad_corr_price
theorem reflect_corr_error {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |D 2 (corrFn D497 11 reflect) x-D 2 reflect x|≤201/1000 :=
  (corrD2_error true (k:=10) (by decide) hx).trans reflect_corr_price
#print axioms broad_corr_error
#print axioms reflect_corr_error
end EHReflect.Resolution.K497
