import EHReflect.RadiusSlot

/-! At each point a single positive summand pays for the largest truncated reciprocal. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset
open scoped ContDiff

open Moments Grid

variable {D : ℕ} {t : Parts} {x : ℝ}

theorem chip_head (hd : 0 < D) (hx : 0 ≤ x) (i : ℕ) :
    term i x * inverseAt D x ≤ chip D i * term (i-1) x := by
  cases i with
  | zero =>
    simp only [Nat.zero_sub,term_zero,one_mul,mul_one,chip,ite_true]
    exact (one_div_le_one_div_of_le (by positivity : (0:ℝ)<1/D) (le_max_left _ x)).trans_eq
      (by rw [one_div_one_div])
  | succ i =>
    have hh : 0 < max (1/(D:ℝ)) x := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    rw [Nat.succ_sub_one,chip,if_neg (by omega),Nat.cast_succ,inverseAt,mul_one_div,
      div_le_iff₀ hh]
    have hn : 0 ≤ term i x := by unfold term;positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ x)
      (by positivity : 0 ≤ 1/((i:ℝ)+1)*term i x))
    rw [mul_assoc,mul_comm (term i x),term_succ]
    exact le_of_eq (by field_simp)

theorem choose_slot (hd : 0 < D) (ht : inBox t) (hx : x ∈ t)
    (u : Word) (hl : t.length = u.length) :
    ∃ i ∈ range u.length, mon u t * inverseAt D x ≤
      chip D (slot u i) * mon (eraseOne u i) t := by
  induction u generalizing t with
  | nil => simp only [List.length_nil,List.length_eq_zero_iff] at hl; simp [hl] at hx
  | cons a u ih =>
    cases t with
    | nil => simp at hx
    | cons y t =>
      have hy := (ht y List.mem_cons_self).1
      have ht' : inBox t := ht.tail
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rcases List.mem_cons.mp hx with rfl|hx
      · refine ⟨0,by simp,?_⟩
        rw [mon_cons,slot,eraseOne,mon_cons,mul_right_comm,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (chip_head hd hy a) (mon_bounds u ht').1
      · obtain ⟨i,hi,h⟩ := ih ht' hx hl
        refine ⟨i+1,by simpa using hi,?_⟩
        rw [mon_cons,slot,eraseOne,mon_cons,mul_assoc,mul_left_comm (chip D (slot u i))]
        exact mul_le_mul_of_nonneg_left h (by unfold term;positivity)

theorem slot_point (hd : 0 < D) (ht : inBox t) (hp : 0 < t.length)
    (u : Word) (hl : t.length = u.length) :
    mon u t * radius D t ≤ ∑ i ∈ range u.length,
      chip D (slot u i) * mon (eraseOne u i) t := by
  obtain ⟨i,hi,h⟩ := choose_slot hd ht (least_mem ht hp) u hl
  exact h.trans (single_le_sum (fun j _ => mul_nonneg (chip_nn D (slot u j))
    (mon_bounds (eraseOne u j) ht).1) hi)

#print axioms chip_head
#print axioms choose_slot
#print axioms slot_point

end EHReflect.Resolution.Radius
