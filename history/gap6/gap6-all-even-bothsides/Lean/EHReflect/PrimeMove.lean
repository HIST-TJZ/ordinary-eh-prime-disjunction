import EHReflect.PrimeOrders
import Mathlib.Data.List.InsertIdx

/-! Actual bijections on the labels of prime factors. -/
noncomputable section
namespace EHReflect.Arithmetic
open Limit Finset

def put (i : ℕ) (t : List ℕ) :=
  if i < t.length then t.tail.insertIdx i (t.getD 0 0) else t

def pull (i : ℕ) (t : List ℕ) :=
  if i < t.length then t.getD i 0 :: t.eraseIdx i else t

theorem put_perm (i : ℕ) (t : List ℕ) : (put i t).Perm t := by
  rw [put]
  split
  · next h =>
      cases t with
      | nil => simp at h
      | cons x t =>
        rw [List.tail_cons,List.getD_cons_zero]
        exact List.perm_insertIdx x t (by simp only [List.length_cons] at h; omega)
  · exact List.Perm.refl _

theorem pull_perm (i : ℕ) (t : List ℕ) : (pull i t).Perm t := by
  rw [pull]
  split
  · next h =>
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
      exact List.getElem_cons_eraseIdx_perm h
  · exact List.Perm.refl _

theorem put_pull (i : ℕ) (t : List ℕ) : put i (pull i t) = t := by
  rw [put,(pull_perm _ _).length_eq,pull]
  by_cases h : i < t.length
  · rw [if_pos h,if_pos h,List.tail_cons,List.getD_cons_zero,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h]
    exact List.insertIdx_eraseIdx_getElem h
  · rw [if_neg h,if_neg h]

theorem pull_put (i : ℕ) (t : List ℕ) : pull i (put i t) = t := by
  have hh := (put_perm i t).length_eq
  rw [pull,hh]
  by_cases h : i < t.length
  · have hi := h.trans_eq hh.symm
    rw [if_pos h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    cases t with
    | nil => simp at h
    | cons x t =>
      simp only [put,if_pos h,List.tail_cons,List.getD_cons_zero] at hi ⊢
      rw [List.getElem_insertIdx_self hi,List.eraseIdx_insertIdx]
      rfl
  · rw [if_neg h,put,if_neg h]

theorem put_digits {i : ℕ} {t : List ℕ} (L : ℝ) (h : i < t.length) :
    digits L (put i t) = back i (digits L t) := by
  cases t with
  | nil => simp at h
  | cons x t =>
    simp only [put,if_pos h,List.tail_cons,List.getD_cons_zero,digits,back,List.map_cons,
      List.map_insertIdx]

theorem put_mem {n : ℕ} {t : List ℕ} (i : ℕ) (h : t ∈ orders n) : put i t ∈ orders n :=
  orders_mem.mpr ((put_perm i t).trans (orders_mem.mp h))

theorem pull_mem {n : ℕ} {t : List ℕ} (i : ℕ) (h : t ∈ orders n) : pull i t ∈ orders n :=
  orders_mem.mpr ((pull_perm i t).trans (orders_mem.mp h))

#print axioms put_pull
#print axioms pull_put
end EHReflect.Arithmetic
