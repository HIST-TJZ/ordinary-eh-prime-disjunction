import EHReflect.CutsEdge
import EHReflect.CutsAbel

/-! Integrate the exact insertion identity and count preimages of each surviving cut. -/
noncomputable section
namespace EHReflect.Moments.Cuts
open Filter Topology MeasureTheory Set Finset


def row (n : ℕ) (f : Parts → ℝ) (w : ℝ → ℝ) (t : Parts) :=
  ∑ i ∈ range n, edge f w i t
def average (n : ℕ) (f : Parts → ℝ) (w : ℝ → ℝ) :=
  ((n-1).factorial : ℝ) * ∫ t, row n f w t ∂simplex n 1

variable {i n : ℕ} {f g : Parts → ℝ} {w : ℝ → ℝ}

theorem finite_test {m k : ℕ} {F : ℕ → Parts → ℝ}
    (h : ∀ i < m, STest k (F i)) : STest k (fun t => ∑ i ∈ range m, F i t) := by
  induction m with
  | zero => simpa using STest.const k 0
  | succ m ih =>
    simp only [sum_range_succ]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).add (h m (Nat.lt_succ_self m))

theorem row_test (hf : STest (n+1) f) (hw : Rise w) :
    STest (n+1) (row n f w) :=
  finite_test (F:=edge f w) (fun _ hi => edge_test hf hw hi)

theorem lift_test (hf : STest (n+2) f) : STest (n+1) (liftSum n f) :=
  finite_test (F:=fun j => branch j f) (fun _ hj => hf.branch_test hj)

theorem row_int (hf : STest (n+1) f) (hw : Rise w) :
    (∫ t, row n f w t ∂simplex n 1) =
      ∑ i ∈ range n, ∫ t, edge f w i t ∂simplex n 1 :=
  integral_finset_sum _ (fun _ hi => (edge_test hf hw (Finset.mem_range.mp hi)).integrable le_rfl)

theorem edge_int (hf : STest (n+2) f) (ht : TailSym f) (hw : Rise w) (hi : i < n) :
    (∫ t, edge (liftSum n f) w i t ∂simplex n 1) =
      ∑ j ∈ range (n+1), ∫ t, edge f w (after i j) t ∂simplex (n+1) 1 := by
  have hy (j : ℕ) : STest (n+2) (edge f w (after i j)) :=
    edge_test hf hw (Nat.lt_succ_of_le (after_le hi j))
  have hm : (∫ t, edge (liftSum n f) w i t ∂simplex n 1) =
      ∫ t, ∑ j ∈ range (n+1), branch j (edge f w (after i j)) t ∂simplex n 1 := by
    apply integral_congr_ae
    filter_upwards [simplex_box n (le_refl (1:ℝ))] with t h
    exact edge_lift hf ht w hi h.1 h.2
  rw [hm,integral_finset_sum _ (fun j hj =>
    ((hy j).branch_test (Finset.mem_range.mp hj)).integrable le_rfl)]
  exact sum_congr rfl fun j hj =>
    (hy j).branch_eq (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) zero_le_one le_rfl

theorem insert_int (hf : STest (n+2) f) (ht : TailSym f) (hw : Rise w) :
    (∫ t, row n (liftSum n f) w t ∂simplex n 1) =
      (n:ℝ)*(∫ t, row (n+1) f w t ∂simplex (n+1) 1) := by
  rw [row_int (lift_test hf) hw,row_int hf hw]
  exact (sum_congr rfl (fun _ hi => edge_int hf ht hw (Finset.mem_range.mp hi))).trans
    (collapse n (fun i => ∫ t, edge f w i t ∂simplex (n+1) 1))

theorem average_sub (hf : STest (n+1) f) (hg : STest (n+1) g) (hw : Rise w) :
    average n (fun t => f t - g t) w = average n f w - average n g w := by
  have he (t : Parts) : row n (fun t => f t - g t) w t = row n f w t - row n g w t := by
    unfold row
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold edge item
    ring
  unfold average
  simp_rw [he]
  rw [integral_sub ((row_test hf hw).integrable le_rfl)
    ((row_test hg hw).integrable le_rfl),mul_sub]

theorem difference (hf : AllTests f) (ht : TailSym f) (hw : Rise w) (hn : 0 < n) :
    average (n+1) f w - average n f w = average n (fun t => liftSum n f t - f t) w := by
  rw [average_sub (lift_test (hf _)) (hf _) hw]
  congr 1
  rw [average,average,insert_int (hf _) ht hw]
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    ring

#print axioms edge_int
#print axioms insert_int
#print axioms difference

end EHReflect.Moments.Cuts
