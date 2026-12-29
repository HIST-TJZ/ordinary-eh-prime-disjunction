import EHReflect.TinyBand91
noncomputable section
namespace EHReflect.Arithmetic.Tiny91
open Finset Limit Filter Topology MeasureTheory Set Moments

theorem first_int {d : ℝ} (hd : 0<d) (hd' : (201/100)*d≤1) :
    (∫ t,tent d (firstVal t) ∂simplex 2 1)≤(102/100)*d := by
  let g := fun t : Parts=>tent d (firstVal t)
  have hg : Continuous g := (tent_cont d).comp firstVal_cont
  have htest : STest 3 g := continuous_STest hg _
  change (∫ t,g t ∂simplex 2 1)≤_
  rw [htest.split zero_le_one le_rfl]
  refine (intervalIntegral.integral_mono_on zero_le_one (htest.split_int zero_le_one le_rfl)
    ((tent_cont d).intervalIntegrable (μ:=volume) 0 1) ?_).trans (tent_int hd hd')
  intro x _
  unfold residual g
  have hconst : (fun l : Parts=>tent d (firstVal (x::l)))=fun _ : Parts=>tent d x := rfl
  rw [hconst,integral_const]
  simp only [smul_eq_mul]
  exact mul_le_of_le_one_left (tent_nn _ _) (simplex_mass_le _ _)

theorem coord_int {d : ℝ} (hd : 0<d) (hd' : (201/100)*d≤1) {i : ℕ} (hi : i≤2) :
    (∫ t,tent d (t.getD i 0) ∂simplex 2 1)≤(102/100)*d := by
  let g := fun t : Parts=>tent d (firstVal t)
  have hg : STest 3 g := continuous_STest ((tent_cont d).comp firstVal_cont) _
  have hh := bring_ok hi 1 zero_le_one le_rfl g hg
  change (∫ t,g (bring i t) ∂simplex 2 1)≤_
  rw [hh]
  exact first_int hd hd'

theorem bandSum_int {d : ℝ} (hd : 0<d) (hd' : (201/100)*d≤1) :
    (∫ t,bandSum d t ∂simplex 2 1)≤(306/100)*d := by
  unfold bandSum
  rw [integral_finset_sum]
  · calc
      _ ≤ ∑ i∈range 3,(102/100)*d :=
        sum_le_sum (fun i hi=>coord_int hd hd' (Nat.le_of_lt_succ (mem_range.mp hi)))
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];norm_num;ring
  · intro i hi
    exact (continuous_STest ((tent_cont d).comp (parts_coord i)) (3:ℕ)).integrable le_rfl

theorem pieces_int {d : ℝ} (hd : 0<d) (hd' : (201/100)*d≤1) :
    (∑ i∈range 3,∫ t,headPiece d i t ∂simplex 2 1)≤(306/100)*d := by
  rw [← integral_finset_sum]
  · refine (integral_mono ?_ ((continuous_STest (bandSum_cont d) _).integrable le_rfl)
      (pieces_le d)).trans (bandSum_int hd hd')
    exact (continuous_STest (continuous_finset_sum _ fun i _=>headPiece_cont d i) _).integrable le_rfl
  · intro i hi
    exact (continuous_STest (headPiece_cont d i) _).integrable le_rfl

#print axioms first_int
#print axioms bandSum_int
#print axioms pieces_int
end EHReflect.Arithmetic.Tiny91
