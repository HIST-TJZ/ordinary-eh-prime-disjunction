import EHReflect.DirectMark224
import EHReflect.FiniteCharges
import EHReflect.RowsMono
import EHReflect.ProfileTest
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Set Topology Filter Four
open DirectMark224

theorem roughLength_le91 {X Y : ℕ} (hY : RealColumn X Y) {rho : ℝ}
    (hr : 0<rho) (hr' : rho≤1) (h : rho≤least (parts (Real.log X) Y)) {N : ℕ}
    (hN : 1≤rho*N) : (parts (Real.log X) Y).length≤N := by
  have H (l : Parts) (hl : ∀ t∈l,rho≤t) : rho*l.length≤l.sum := by
    induction l with
    | nil => simp
    | cons t l ih =>
      obtain ⟨ht,hl⟩ := List.forall_mem_cons.mp hl
      have hh := ih hl
      simp only [List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      nlinarith only [ht,hh]
  have hh := H _ ((least_ge hr').mp h)
  rw [parts_sum _ hY.sq] at hh
  have hle : rho*((parts (Real.log X) Y).length:ℝ)≤rho*N := hh.trans (hY.part_le.trans hN)
  exact_mod_cast (le_of_mul_le_mul_left hle hr)

theorem parts_inBox91 {X Y : ℕ} (hY : RealColumn X Y) : inBox (parts (Real.log X) Y) := by
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  exact Set.Ioc_subset_Icc_self (coord_range hY.log_pos (hY.primes_mem (mem_toList.mp hp)))

theorem absPair_rough91 {X Y Z : ℕ} (hY : RealColumn X Y) (hZ : RealColumn X Z)
    {rho : ℝ} (hr : 0<rho) (hr' : rho≤1) {N : ℕ} (hN : 1≤rho*N)
    {F G : ℝ→ℝ} {B D : ℝ}
    (hF : ∀ x,0≤x→|F x|≤B) (hG : ∀ x,0≤x→|G x|≤D) :
    |sieve (Real.log X) F Y*sieve (Real.log X) G Z|≤pairTail X rho F G Y Z+
      ((2:ℝ)^(2*N)*B*D)*((auxLane rho).actual (Real.log X) Y*(auxLane rho).actual (Real.log X) Z) := by
  have hB := (abs_nonneg (F 0)).trans (hF 0 le_rfl)
  have hD := (abs_nonneg (G 0)).trans (hG 0 le_rfl)
  have hn : 0≤((2:ℝ)^(2*N)*B*D)*((auxLane rho).actual (Real.log X) Y*(auxLane rho).actual (Real.log X) Z) :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  by_cases hh : min (least (parts (Real.log X) Y)) (least (parts (Real.log X) Z))<rho
  · unfold pairTail bottom
    rw [if_pos hh]
    have hF1 : rescale 1 F=F := by funext x; simp [rescale]
    have hG1 : rescale 1 G=G := by funext x; simp [rescale]
    rw [weightAt,weightAt,hF1,hG1]
    exact le_add_of_nonneg_right hn
  · have hcut := le_min_iff.mp (le_of_not_gt hh)
    have hA : (auxLane rho).actual (Real.log X) Y=1 := by
      apply aux_unit hr
      intro p hp
      exact (least_ge hr').mp hcut.1 _ (List.mem_map.mpr ⟨p,mem_toList.mpr hp,rfl⟩)
    have hA' : (auxLane rho).actual (Real.log X) Z=1 := by
      apply aux_unit hr
      intro p hp
      exact (least_ge hr').mp hcut.2 _ (List.mem_map.mpr ⟨p,mem_toList.mpr hp,rfl⟩)
    rw [pairTail,if_neg (show ¬(min (bottom X Y) (bottom X Z)<rho) from hh),hA,hA',one_mul,mul_one,zero_add,abs_mul]
    have hY1 := diff_box_bound hF (parts_inBox91 hY) (x:=0) le_rfl
    have hZ1 := diff_box_bound hG (parts_inBox91 hZ) (x:=0) le_rfl
    have hY2 := (hY1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (roughLength_le91 hY hr hr' hcut.1 hN)) hB))
    have hZ2 := (hZ1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (roughLength_le91 hZ hr hr' hcut.2 hN)) hD))
    have H := mul_le_mul hY2 hZ2 (abs_nonneg _) (by positivity)
    change |diff (parts (Real.log X) Y) F 0| * |diff (parts (Real.log X) Z) G 0|≤_
    rw [show (2:ℝ)^(2*N)=2^N*2^N by rw [two_mul,pow_add]]
    exact H.trans_eq (by ring)

#print axioms absPair_rough91
end EHReflect.Arithmetic
