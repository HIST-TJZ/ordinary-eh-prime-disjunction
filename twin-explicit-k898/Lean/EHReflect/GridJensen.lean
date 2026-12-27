import EHReflect.GridEvaluate

/-! Pointwise square majorization and positive-exponent shifts. The coefficient of a count vector with a zero entry vanishes. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution.Geo

def curve (D : ℕ) (F : ℕ → ℝ) (x : ℝ) := poly D F x (1-x)

theorem jensen (D : ℕ) (F : ℕ → ℝ) {t : Parts} (ht : t.sum = 1) (hb : inBox t) :
    (Q (curve D F) t)^2 ≤ ∑ w ∈ counts t.length D, basis D w t * (fd w F)^2 := by
  have he := evaluate D F t
  rw [ht] at he
  let y := Q (curve D F) t
  change y = _ at he
  have hu : (∑ w ∈ counts t.length D, basis D w t * (2*y*fd w F-y^2)) = y^2 := by
    simp only [mul_sub,mul_left_comm (basis D _ t) (2*y),sum_sub_distrib,← mul_sum,← sum_mul,
      ← he,basis_sum D ht]
    ring
  refine le_trans hu.symm.le (sum_le_sum ?_)
  intro w _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (mon_bounds w hb).1)
  linarith only [sq_nonneg (fd w F-y)]

def higher (w : Word) := w.map Nat.succ

theorem higher_len (w : Word) : (higher w).length = w.length := List.length_map Nat.succ

theorem higher_sum (w : Word) : (higher w).sum = grade w := by
  induction w with
  | nil => simp [higher,grade]
  | cons a w ih =>
    rw [show higher (a::w) = (a+1)::higher w by rfl,List.sum_cons,ih]
    simp only [grade,List.sum_cons,List.length_cons]
    omega

theorem higher_pos (w : Word) : 0 ∉ higher w := by simp [higher]

theorem higher_prod (w : Word) : 0 < ((higher w).prod:ℝ) := by
  induction w with
  | nil => simp [higher]
  | cons a w ih =>
    rw [show higher (a::w) = (a+1)::higher w by rfl,List.prod_cons,Nat.cast_mul]
    positivity

theorem lower {w : Word} (hw : 0 ∉ w) : ∃ u, w = higher u := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    simp only [List.mem_cons,not_or] at hw
    obtain ⟨u,rfl⟩ := ih hw.2
    cases a with
    | zero => exact (hw.1 rfl).elim
    | succ a => exact ⟨a::u,rfl⟩

theorem raise_prod (w : Word) (t : Parts) (ht : t.length=w.length) :
    mon w t * t.prod = (higher w).prod * mon (higher w) t := by
  induction w generalizing t with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero ht]
    simp [higher]
  | cons a w ih =>
    cases t with
    | nil => simp at ht
    | cons x t =>
      have he := ih t (by simpa using ht)
      rw [mon_cons,List.prod_cons,show higher (a::w) = (a+1)::higher w by rfl,
        List.prod_cons,mon_cons,Nat.cast_mul,Nat.cast_succ]
      calc
        _ = (x*term a x) * (mon w t*t.prod) := by ring
        _ = _ := by rw [he,term_succ];ring

#print axioms jensen
#print axioms higher_len
#print axioms higher_sum
#print axioms higher_pos
#print axioms higher_prod
#print axioms lower
#print axioms raise_prod
end EHReflect.Grid
