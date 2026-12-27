import EHReflect.K91SlabCells0
import EHReflect.K91SlabCells1
import EHReflect.K91SlabCells2
import EHReflect.K91SlabCells3
noncomputable section
namespace EHReflect.Resolution.K91
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sumNat : ℕ→(ℕ→ℕ)→ℕ
| 0,_ => 0
| n+1,g => sumNat n g + g n
theorem sumNat_eq (n : ℕ) (g : ℕ→ℕ) : sumNat n g=∑ i∈range n,g i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat,ih,sum_range_succ]
theorem slabCells (j : ℕ) (hj : j<52) : 1≤slabC j ∧ slabC j≤5 ∧ 2≤slabN j ∧
    (slabN j:ℚ)≤(slabC j:ℚ)/slabW j ∧
    (slabC j:ℚ)/slabW j<(slabN j:ℚ)+1 ∧
    slabW j≤1/6 ∧ slabN j+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow j (slabC j) (slabN j)≤(slabLR j:ℚ)/10^24 ∧
    slabWeighted j (slabC j) (slabN j)≤(slabJR j:ℚ)/10^40 := by
  interval_cases j
  · exact slab_cell0
  · exact slab_cell1
  · exact slab_cell2
  · exact slab_cell3
  · exact slab_cell4
  · exact slab_cell5
  · exact slab_cell6
  · exact slab_cell7
  · exact slab_cell8
  · exact slab_cell9
  · exact slab_cell10
  · exact slab_cell11
  · exact slab_cell12
  · exact slab_cell13
  · exact slab_cell14
  · exact slab_cell15
  · exact slab_cell16
  · exact slab_cell17
  · exact slab_cell18
  · exact slab_cell19
  · exact slab_cell20
  · exact slab_cell21
  · exact slab_cell22
  · exact slab_cell23
  · exact slab_cell24
  · exact slab_cell25
  · exact slab_cell26
  · exact slab_cell27
  · exact slab_cell28
  · exact slab_cell29
  · exact slab_cell30
  · exact slab_cell31
  · exact slab_cell32
  · exact slab_cell33
  · exact slab_cell34
  · exact slab_cell35
  · exact slab_cell36
  · exact slab_cell37
  · exact slab_cell38
  · exact slab_cell39
  · exact slab_cell40
  · exact slab_cell41
  · exact slab_cell42
  · exact slab_cell43
  · exact slab_cell44
  · exact slab_cell45
  · exact slab_cell46
  · exact slab_cell47
  · exact slab_cell48
  · exact slab_cell49
  · exact slab_cell50
  · exact slab_cell51
def lowSum : ℚ := (∑ j∈range 52,slabLow j (slabC j) (slabN j))+regLow
def weightedSum : ℚ := (∑ j∈range 52,slabWeighted j (slabC j) (slabN j))+regWeighted
theorem slabLow_total : lowSum≤LUpper := by
  have h := sum_le_sum (s:=range 52) (fun j hj=>(slabCells j (mem_range.mp hj)).2.2.2.2.2.2.2.1)
  rw [←sum_div,←Nat.cast_sum,←sumNat_eq] at h
  have hnum : ((sumNat 52 slabLR:ℕ):ℚ)/10^24+42454/10^24≤LUpper := by decide +kernel
  exact (add_le_add h regLow_upper).trans hnum
theorem slabWeighted_total : weightedSum≤JUpper := by
  have h := sum_le_sum (s:=range 52) (fun j hj=>(slabCells j (mem_range.mp hj)).2.2.2.2.2.2.2.2)
  rw [←sum_div,←Nat.cast_sum,←sumNat_eq] at h
  have hnum : ((sumNat 52 slabJR:ℕ):ℚ)/10^40+11877472/10^40≤JUpper := by decide +kernel
  exact (add_le_add h regWeighted_upper).trans hnum
theorem slabReal_total {L J : ℝ}
    (hL : L≤(∑ j∈range 52,(slabLow j (slabC j) (slabN j):ℝ))+(regLow:ℝ))
    (hJ : J≤(∑ j∈range 52,(slabWeighted j (slabC j) (slabN j):ℝ))+(regWeighted:ℝ)) :
    L≤(LUpper:ℝ) ∧ J≤(JUpper:ℝ) := by
  have hl : (lowSum:ℝ)≤(LUpper:ℝ) := by exact_mod_cast slabLow_total
  have hj : (weightedSum:ℝ)≤(JUpper:ℝ) := by exact_mod_cast slabWeighted_total
  unfold lowSum at hl
  unfold weightedSum at hj
  push_cast at hl hj
  exact ⟨hL.trans hl,hJ.trans hj⟩
#print axioms slabCells
#print axioms slabLow_total
#print axioms slabWeighted_total
#print axioms slabReal_total
end EHReflect.Resolution.K91
