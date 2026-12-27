import EHReflect.K91ExpPoly
import EHReflect.HybridPiece91
noncomputable section
namespace EHReflect.Resolution.K91
open Set MeasureTheory Finset
open EHReflect.Arithmetic.Hybrid91
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def rawComp (lam : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-lam*x) * (match j with
    | 0 => taperRaw x-1
    | 1 => rawD x-lam*(taperRaw x-1)
    | 2 => rawDD x-2*lam*rawD x+lam^2*(taperRaw x-1)
    | 3 => rawDDD x-3*lam*rawDD x+3*lam^2*rawD x-lam^3*(taperRaw x-1)
    | _ => 0)

theorem rawComp_left (lam : ℝ) {j : ℕ} (hj : j≤3) {x : ℝ} (hx : x≤left) :
    rawComp lam j x=0 := by
  have hr : taperRaw x=1 := by
    unfold taperRaw clipU
    change 1-poly (min 1 (max 0 (q x)))=1
    rw [max_eq_left (q_left hx),min_eq_right zero_le_one,poly_zero]
    ring
  have h3 : rawDDD x=0 := by unfold rawDDD;rw [if_neg (fun h=>not_lt_of_ge hx h.1)]
  interval_cases j <;> simp [rawComp,hr,rawD_zero_left hx,rawDD_zero_left hx,h3]

theorem rawComp_right (lam : ℝ) {j : ℕ} (hj : j≤3) {x : ℝ} (hx : right<x) :
    (rawComp lam j x)^2=lam^(2*j)*Real.exp (-(2*lam)*x) := by
  have hr : taperRaw x=0 := by
    unfold taperRaw clipU
    change 1-poly (min 1 (max 0 (q x)))=0
    rw [max_eq_right (zero_le_one.trans (q_right hx.le)),min_eq_left (q_right hx.le),poly_one]
    ring
  have h3 : rawDDD x=0 := by unfold rawDDD;rw [if_neg (fun h=>not_lt_of_ge h.2 hx)]
  have hExp : Real.exp (-lam*x)^2=Real.exp (-(2*lam)*x) := by rw [←Real.exp_nat_mul];congr 1;ring
  interval_cases j <;> simp only [rawComp,hr,rawD_zero_right hx.le,rawDD_zero_right hx.le,h3] <;>
    rw [mul_pow,hExp] <;> norm_num <;> ring

theorem left_eq : left=(taperA:ℝ) := by norm_num [left,taperA]
theorem right_eq : right=(taperB:ℝ) := by norm_num [right,taperB]
theorem span_eq : span=(taperLen:ℝ) := by norm_num [span,left,right,taperLen,taperA,taperB]
theorem comp_mid_20_0 {x : ℝ} (hx : x∈Ioc left right) :
    rawComp 20 0 x= -polyEval (polyH 20 0) (q x)*Real.exp (-( 20:ℝ)*x) := by
  have hh : x∈Icc left right := ⟨hx.1.le,hx.2⟩
  rw [poly20_0]
  unfold rawComp
  simp only [raw_middle hh,rawD_middle hh,rawDD_middle hh,rawDDD,if_pos hx]
  simp only [taperP,taperP1,taperP2,taperP3,polyEval,poly]
  norm_num [Finset.sum_range_succ,span,left,right]
  ring
theorem poly_square_20_0 (x : ℝ) :
    polyEval (polyMul (polyH 20 0) (polyH 20 0)) x=(polyEval (polyH 20 0) x)^2 := by
  rw [sqpoly20_0,poly20_0]
  unfold polyEval
  norm_num [Finset.sum_range_succ]
  ring
theorem comp_mid_20_1 {x : ℝ} (hx : x∈Ioc left right) :
    rawComp 20 1 x= -polyEval (polyH 20 1) (q x)*Real.exp (-( 20:ℝ)*x) := by
  have hh : x∈Icc left right := ⟨hx.1.le,hx.2⟩
  rw [poly20_1]
  unfold rawComp
  simp only [raw_middle hh,rawD_middle hh,rawDD_middle hh,rawDDD,if_pos hx]
  simp only [taperP,taperP1,taperP2,taperP3,polyEval,poly]
  norm_num [Finset.sum_range_succ,span,left,right]
  ring
theorem poly_square_20_1 (x : ℝ) :
    polyEval (polyMul (polyH 20 1) (polyH 20 1)) x=(polyEval (polyH 20 1) x)^2 := by
  rw [sqpoly20_1,poly20_1]
  unfold polyEval
  norm_num [Finset.sum_range_succ]
  ring
theorem comp_mid_20_2 {x : ℝ} (hx : x∈Ioc left right) :
    rawComp 20 2 x= -polyEval (polyH 20 2) (q x)*Real.exp (-( 20:ℝ)*x) := by
  have hh : x∈Icc left right := ⟨hx.1.le,hx.2⟩
  rw [poly20_2]
  unfold rawComp
  simp only [raw_middle hh,rawD_middle hh,rawDD_middle hh,rawDDD,if_pos hx]
  simp only [taperP,taperP1,taperP2,taperP3,polyEval,poly]
  norm_num [Finset.sum_range_succ,span,left,right]
  ring
theorem poly_square_20_2 (x : ℝ) :
    polyEval (polyMul (polyH 20 2) (polyH 20 2)) x=(polyEval (polyH 20 2) x)^2 := by
  rw [sqpoly20_2,poly20_2]
  unfold polyEval
  norm_num [Finset.sum_range_succ]
  ring
theorem comp_mid_20_3 {x : ℝ} (hx : x∈Ioc left right) :
    rawComp 20 3 x= -polyEval (polyH 20 3) (q x)*Real.exp (-( 20:ℝ)*x) := by
  have hh : x∈Icc left right := ⟨hx.1.le,hx.2⟩
  rw [poly20_3]
  unfold rawComp
  simp only [raw_middle hh,rawD_middle hh,rawDD_middle hh,rawDDD,if_pos hx]
  simp only [taperP,taperP1,taperP2,taperP3,polyEval,poly]
  norm_num [Finset.sum_range_succ,span,left,right]
  ring
theorem poly_square_20_3 (x : ℝ) :
    polyEval (polyMul (polyH 20 3) (polyH 20 3)) x=(polyEval (polyH 20 3) x)^2 := by
  rw [sqpoly20_3,poly20_3]
  unfold polyEval
  norm_num [Finset.sum_range_succ]
  ring
theorem comp_mid_40_0 {x : ℝ} (hx : x∈Ioc left right) :
    rawComp 40 0 x= -polyEval (polyH 40 0) (q x)*Real.exp (-( 40:ℝ)*x) := by
  have hh : x∈Icc left right := ⟨hx.1.le,hx.2⟩
  rw [poly40_0]
  unfold rawComp
  simp only [raw_middle hh,rawD_middle hh,rawDD_middle hh,rawDDD,if_pos hx]
  simp only [taperP,taperP1,taperP2,taperP3,polyEval,poly]
  norm_num [Finset.sum_range_succ,span,left,right]
  ring
theorem poly_square_40_0 (x : ℝ) :
    polyEval (polyMul (polyH 40 0) (polyH 40 0)) x=(polyEval (polyH 40 0) x)^2 := by
  rw [sqpoly40_0,poly40_0]
  unfold polyEval
  norm_num [Finset.sum_range_succ]
  ring
theorem comp_mid_40_1 {x : ℝ} (hx : x∈Ioc left right) :
    rawComp 40 1 x= -polyEval (polyH 40 1) (q x)*Real.exp (-( 40:ℝ)*x) := by
  have hh : x∈Icc left right := ⟨hx.1.le,hx.2⟩
  rw [poly40_1]
  unfold rawComp
  simp only [raw_middle hh,rawD_middle hh,rawDD_middle hh,rawDDD,if_pos hx]
  simp only [taperP,taperP1,taperP2,taperP3,polyEval,poly]
  norm_num [Finset.sum_range_succ,span,left,right]
  ring
theorem poly_square_40_1 (x : ℝ) :
    polyEval (polyMul (polyH 40 1) (polyH 40 1)) x=(polyEval (polyH 40 1) x)^2 := by
  rw [sqpoly40_1,poly40_1]
  unfold polyEval
  norm_num [Finset.sum_range_succ]
  ring
theorem comp_mid_40_2 {x : ℝ} (hx : x∈Ioc left right) :
    rawComp 40 2 x= -polyEval (polyH 40 2) (q x)*Real.exp (-( 40:ℝ)*x) := by
  have hh : x∈Icc left right := ⟨hx.1.le,hx.2⟩
  rw [poly40_2]
  unfold rawComp
  simp only [raw_middle hh,rawD_middle hh,rawDD_middle hh,rawDDD,if_pos hx]
  simp only [taperP,taperP1,taperP2,taperP3,polyEval,poly]
  norm_num [Finset.sum_range_succ,span,left,right]
  ring
theorem poly_square_40_2 (x : ℝ) :
    polyEval (polyMul (polyH 40 2) (polyH 40 2)) x=(polyEval (polyH 40 2) x)^2 := by
  rw [sqpoly40_2,poly40_2]
  unfold polyEval
  norm_num [Finset.sum_range_succ]
  ring
theorem comp_mid_40_3 {x : ℝ} (hx : x∈Ioc left right) :
    rawComp 40 3 x= -polyEval (polyH 40 3) (q x)*Real.exp (-( 40:ℝ)*x) := by
  have hh : x∈Icc left right := ⟨hx.1.le,hx.2⟩
  rw [poly40_3]
  unfold rawComp
  simp only [raw_middle hh,rawD_middle hh,rawDD_middle hh,rawDDD,if_pos hx]
  simp only [taperP,taperP1,taperP2,taperP3,polyEval,poly]
  norm_num [Finset.sum_range_succ,span,left,right]
  ring
theorem poly_square_40_3 (x : ℝ) :
    polyEval (polyMul (polyH 40 3) (polyH 40 3)) x=(polyEval (polyH 40 3) x)^2 := by
  rw [sqpoly40_3,poly40_3]
  unfold polyEval
  norm_num [Finset.sum_range_succ]
  ring
theorem rawComp_middle {lam : ℕ} (hl : lam=20∨lam=40) {j : ℕ} (hj : j≤3) {x : ℝ}
    (hx : x∈Ioc left right) :
    rawComp lam j x= -polyEval (polyH lam j) (q x)*Real.exp (-(lam:ℝ)*x) := by
  rcases hl with rfl|rfl <;> interval_cases j
  · exact comp_mid_20_0 hx
  · exact comp_mid_20_1 hx
  · exact comp_mid_20_2 hx
  · exact comp_mid_20_3 hx
  · exact comp_mid_40_0 hx
  · exact comp_mid_40_1 hx
  · exact comp_mid_40_2 hx
  · exact comp_mid_40_3 hx
theorem poly_square {lam : ℕ} (hl : lam=20∨lam=40) {j : ℕ} (hj : j≤3) (x : ℝ) :
    polyEval (polyMul (polyH lam j) (polyH lam j)) x=(polyEval (polyH lam j) x)^2 := by
  rcases hl with rfl|rfl <;> interval_cases j
  · exact poly_square_20_0 x
  · exact poly_square_20_1 x
  · exact poly_square_20_2 x
  · exact poly_square_20_3 x
  · exact poly_square_40_0 x
  · exact poly_square_40_1 x
  · exact poly_square_40_2 x
  · exact poly_square_40_3 x
#print axioms rawComp_middle
#print axioms poly_square
end EHReflect.Resolution.K91
