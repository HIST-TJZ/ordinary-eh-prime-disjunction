import EHReflect.K91Symmetry
import EHReflect.GridCount
import Mathlib.Data.List.Rotate
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid
theorem sumGetD91 (w : Word) :
    (∑ i ∈ range w.length, (w.getD i 0 : ℝ)) = w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih,List.sum_cons,Nat.cast_add]
    ring

theorem rotateHead91 {w : Word} {j : ℕ} (hj : j<w.length) :
    (w.rotate j).getD 0 0=w.getD j 0 := by
  -- getD is getElem? with a default
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  have h := List.head?_rotate hj
  simpa only [List.head?_eq_getElem?] using congrArg (fun x : Option ℕ => x.getD 0) h

theorem rotateSum91 (n k j : ℕ) (F : Word → ℝ) :
    (∑ w ∈ counts n k, F (w.rotate j)) = ∑ w ∈ counts n k, F w := by
  have hf (m : ℕ) : ∀ w ∈ counts n k, w.rotate m ∈ counts n k := by
    intro w hw
    rw [Grid.mem,(List.rotate_perm w m).length_eq,(List.rotate_perm w m).sum_eq]
    exact Grid.mem.mp hw
  have inv : ∀ w ∈ counts n k, (w.rotate j).rotate (n-j%n)=w := by
    intro w hw
    have hn := (Grid.mem.mp hw).1
    by_cases hz : n=0
    · have hnil : w=[] := List.eq_nil_of_length_eq_zero (hn.trans hz)
      simp [hnil]
    · rw [← List.rotate_mod w j,hn,List.rotate_rotate]
      have hmod : j%n ≤ n := (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)).le
      rw [Nat.add_sub_of_le hmod,← hn,List.rotate_length]
  have inv2 : ∀ w ∈ counts n k, (w.rotate (n-j%n)).rotate j=w := by
    intro w hw
    rw [List.rotate_rotate,Nat.add_comm,← List.rotate_rotate]
    exact inv w hw
  exact sum_bij' (fun w _ => w.rotate j) (fun w _ => w.rotate (n-j%n))
    (hf j) (hf (n-j%n)) inv inv2 (fun _ _ => rfl)

theorem sizeBias91 (n k : ℕ) (F : Word → ℝ)
    (hs : ∀ w v, w.Perm v → F w=F v) :
    (n:ℝ)*(∑ w ∈ counts n k, (w.getD 0 0:ℝ)*F w) =
      (k:ℝ)*(∑ w ∈ counts n k,F w) := by
  have h (j : ℕ) (hj : j ∈ range n) :
      (∑ w ∈ counts n k,(w.getD j 0:ℝ)*F w) =
      ∑ w ∈ counts n k,(w.getD 0 0:ℝ)*F w := by
    rw [← rotateSum91 n k j (fun w => (w.getD 0 0:ℝ)*F w)]
    apply sum_congr rfl
    intro w hw
    have ht := (Grid.mem.mp hw).1
    rw [rotateHead91 (by simpa only [ht] using mem_range.mp hj),
      hs _ _ (List.rotate_perm w j)]
  calc
    _ = ∑ j ∈ range n, ∑ w ∈ counts n k,(w.getD j 0:ℝ)*F w := by
      rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro w hw
      rw [← sum_mul,← (Grid.mem.mp hw).1,sumGetD91,(Grid.mem.mp hw).2]

#print axioms sizeBias91
end EHReflect.Moments.Coupled
