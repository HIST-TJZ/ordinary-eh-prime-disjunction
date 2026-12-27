import EHReflect.RadiusNat42Fee
import EHReflect.RadiusD45Residual

noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Weighted Separate Coupling Four Mirror

structure MeshFlex45A9Q34 (m z G q L r : ℕ) : Prop where
  bulk : 2 ≤ m
  window : 2 ≤ z
  relative : Path.width m ≤ Path.band z
  rankLimit : 50*(Path.width m+2*Path.band z)*((2^9:ℕ):ℝ) ≤ 1
  rough : 2*Path.band z ≤ Four.dy L/400
  samples : 10≤L
  low : L≤61
  bits : r≤2^9
  high : r=512
  data : 46 ≤ G
  fee : 34 ≤ q

variable {p m z G q L r n : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {F : ℝ → ℝ} {ρ : ℝ} {c : Parts → ℝ} {s : Bool}

theorem MeshFlex45A9Q34.nat_joint_pos (h : MeshFlex45A9Q34 m z G q L r) :
    0 < Path.width m+2*Path.band z :=
  add_pos (Path.width_pos h.bulk) (mul_pos (by norm_num) (Path.band_pos h.window))

theorem MeshFlex45A9Q34.nat_joint_rank (h : MeshFlex45A9Q34 m z G q L r) :
    50*(Path.width m+2*Path.band z)*(r:ℝ)≤1 :=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast h.bits : (r:ℝ)≤((2^9:ℕ):ℝ))
    (mul_nonneg (by norm_num) h.nat_joint_pos.le)).trans h.rankLimit

theorem MeshFlex45A9Q34.nat_rough (h : MeshFlex45A9Q34 m z G q L r) (hρ : Down 2 ρ (-L)) :
    2*Path.band z≤ρ/400 :=
  h.rough.trans (div_le_div_of_nonneg_right ((upDy L).le hρ le_rfl) (by norm_num))

def spendFlex45A9Q34 (L n : ℕ) (c : Parts → ℝ) (F : ℝ → ℝ) :=
  4/((n+1).factorial:ℝ)*(∫ t, c t*(Grid.tested (Speed.length L 9) (Grid.mainN fastD45 9 F) t*radius (2^L) t) ∂simplex n 1)

theorem MeshFlex45A9Q34.piece (h : MeshFlex45A9Q34 m z G q L r)
    (hc : ABudgetNat.Core v T s m z G q 9 c)
    (hF : Continuous (Grid.mainN fastD45 9 F)) (hn : n ∈ ranks r) :
    spendFlex45A9Q34 L n c F ≤
      4*Four.dy q*((2*(fastD45:ℝ)^2)*markedMass (n+1) fastD45 (Grid.coeffs fastD45 9 F) +
        ((2^L:ℕ):ℝ)*fastD45*unitMass (n+1) fastD45 (Grid.coeffs fastD45 9 F)) := by
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  have hn' := mem_range.mp hn
  obtain ⟨C,hc'⟩ := hc.family
  have hpos : Almost (fun t => 0 ≤ c t) := fun _ => .of_forall (fun t => (hc'.bounds t).1)
  have hu : Up 2 ((2*fastD45:ℕ):ℝ) G := by
    rw [show 2*fastD45 = 2^46 by decide,Nat.cast_pow,Nat.cast_ofNat]
    exact (up2Pow 46).raise (by exact_mod_cast h.data)
  have hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*fastD45 → integralMom c w ≤ Four.dy q := by
    intro w hw hp hg
    refine hc.even (by omega) hp (by rw [hw];exact he)
      ⟨le_rfl,Nat.cast_nonneg _,(Nat.cast_le.mpr hg).trans hu.hi⟩ ?_
    rw [hw]
    exact (Nat.succ_le_of_lt hn').trans h.bits
  have hx := radius_rank_two (R:=2^L) (M:=Speed.length L 9) hc.basic hpos hm
    (by decide) (by positivity) (Four.dy_pos _).le hF (Grid.mainN_eq _ _ _)
  unfold spendFlex45A9Q34
  refine (mul_le_mul_of_nonneg_left hx (show 0 ≤ 4/((n+1).factorial:ℝ) by positivity)).trans_eq ?_
  have hp : ((n+1).factorial:ℝ) ≠ 0 := by positivity
  field_simp [hp]
  ring

theorem MeshFlex45A9Q34.sum_cost (h : MeshFlex45A9Q34 m z G q L r)
    (hc : ABudgetNat.Core v T s m z G q 9 c) (hE : Energy45 r F) (hJ : Jets45 F) (hb : Bend F 1664)
    (hF : Continuous (Grid.mainN fastD45 9 F)) :
    (∑ n ∈ ranks r, spendFlex45A9Q34 L n c F) < 2561*Four.dy 34 := by
  have hh := sum_le_sum (fun n hn => h.piece hc hF hn)
  refine hh.trans_lt ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
  unfold Energy45 at hE
  have hU := unit_bound45 hJ hb le_rfl r
  have hU' : ((2^L:ℕ):ℝ)*fastD45 * (∑ n ∈ ranks r,unitMass (n+1) fastD45 (Grid.coeffs fastD45 9 F)) ≤ (1/2:ℝ)^7 := by
    have hP : ((2^L:ℕ):ℝ)*fastD45 = ((2:ℝ)^L/fastD45)*(fastD45:ℝ)^2 := by
      rw [Nat.cast_pow,Nat.cast_ofNat]
      field_simp [show (fastD45:ℝ) ≠ 0 by norm_num [fastD45]]
      ring
    rw [hP,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hU (by positivity)).trans ?_
    have hp : (2:ℝ)^L≤2^61 := pow_le_pow_right₀ (by norm_num) h.low
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ)≤fastD45))
      (by norm_num [fastD45] : (0:ℝ)≤2^22/fastD45)).trans (by norm_num [fastD45])
  have hq : Four.dy q ≤ Four.dy 34 := by
    unfold Four.dy
    exact pow_right_anti₀ (by norm_num) (by norm_num) h.fee
  have hE' := mul_lt_mul_of_pos_left hE (show (0:ℝ)<2 by norm_num)
  rw [← mul_assoc] at hE'
  have htotal := add_lt_add_of_lt_of_le hE' hU'
  have hTotalNN : 0≤2*320+(1/2:ℝ)^7 := by norm_num
  exact ((mul_lt_mul_of_pos_left htotal (by have := Four.dy_pos q; positivity)).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ)≤4)) hTotalNN)).trans_le (by norm_num [Four.dy])

#print axioms MeshFlex45A9Q34.piece
#print axioms MeshFlex45A9Q34.sum_cost
end EHReflect.Resolution.Radius
