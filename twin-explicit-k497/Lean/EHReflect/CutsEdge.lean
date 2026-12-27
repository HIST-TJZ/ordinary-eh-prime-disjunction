import EHReflect.CutsPrefix
import EHReflect.CutsFork

/-! Transport a weighted difference of adjacent distinguished gaps through one inserted split. -/
noncomputable section
namespace EHReflect.Moments.Cuts
open Filter Topology MeasureTheory Set Finset


def item (f : Parts → ℝ) (i : ℕ) (t : Parts) := f (bring i t)
def edge (f : Parts → ℝ) (w : ℝ → ℝ) (i : ℕ) (t : Parts) :=
  w (pos i t) * (item f i t - item f (i+1) t)
def liftSum (n : ℕ) (f : Parts → ℝ) (t : Parts) :=
  ∑ j ∈ range (n+1), branch j f t

variable {i j n : ℕ} {t : Parts} {f : Parts → ℝ} {w : ℝ → ℝ}

theorem item_test (hf : STest (n+1) f) (hi : i ≤ n) :
    STest (n+1) (item f i) :=
  hf.rearrange (bring_meas i) (fun _ hl => bring_perm (by omega))

theorem edge_test (hf : STest (n+1) f) (hw : Rise w) (hi : i < n) :
    STest (n+1) (edge f w i) :=
  (weight_test hw i _).mul ((item_test hf hi.le).sub (item_test hf hi))

theorem branch_edge (hf : STest (n+2) f) (ht : TailSym f) (w : ℝ → ℝ)
    (hi : i < n) (hj : j ≤ n) (hl : t.length = n+1) (hb : inBox t) :
    branch j (edge f w (after i j)) t =
    w (pos i t) * (branch (relocate i j) f (bring i t) -
      branch (relocate (i+1) j) f (bring (i+1) t)) := by
  have hx := after_le hi j
  have h₁ := (item_test hf (hx.trans (Nat.le_succ _))).fork_int hj hl hb
  have h₂ := (item_test hf (Nat.succ_le_succ hx)).fork_int hj hl hb
  have he := pos_fork (t:=t) (i:=i) (j:=j) (by omega) (by omega)
  have h' : branch j (edge f w (after i j)) t =
      w (pos i t) * (branch j (item f (after i j)) t -
        branch j (item f (after i j+1)) t) := by
    unfold branch edge
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h₁ h₂]
  rw [h',after_right,after_left]
  unfold item
  rw [branch_seated ht (by omega) (by omega),branch_seated ht (by omega) (by omega)]

theorem edge_lift (hf : STest (n+2) f) (ht : TailSym f) (w : ℝ → ℝ)
    (hi : i < n) (hl : t.length = n+1) (hb : inBox t) :
    edge (liftSum n f) w i t = ∑ j ∈ range (n+1), branch j (edge f w (after i j)) t := by
  have he : ∀ j ∈ range (n+1), branch j (edge f w (after i j)) t =
      w (pos i t) * (branch (relocate i j) f (bring i t) -
        branch (relocate (i+1) j) f (bring (i+1) t)) :=
    fun j hj => branch_edge hf ht w hi (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hl hb
  rw [sum_congr rfl he,← mul_sum,sum_sub_distrib, sum_relocate hi.le
    (fun j => branch j f (bring i t)),sum_relocate hi (fun j => branch j f (bring (i+1) t))]
  rfl

#print axioms branch_edge
#print axioms edge_lift

end EHReflect.Moments.Cuts
