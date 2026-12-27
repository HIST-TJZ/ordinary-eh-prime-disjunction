import EHReflect.CoupleFirst

/-! Charge the second application at the current rank; the logarithmic potential covers the intervening common cuts. -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

theorem bound_second {G E : Word → ℝ} {N : ℕ} {δ : ℝ}
    (he : Anchor E) (hδ : 0 ≤ δ) (hg : Source G E N)
    (h : Bounded E N ((N:ℝ)*δ) 0) :
    Bounded (corrected G (E [0])) N 0 (3*(N:ℝ)^2*δ) := by
  intro l r p hn
  rw [zero_add]
  cases p with
  | zero => rw [jump_zero,abs_zero]; positivity
  | succ n =>
    have hs := reduced_stats l r n
    change grade (parent l r n) ≤ N at hn
    have hw := first he h (by positivity) _ hs.1 (by omega)
    obtain ⟨hc,_⟩ := coeff_bounds l r n N hn
    rw [jump_succ,corrected_split,hg l r n hn,mul_comm (E [0]),← mul_sub]
    have hh := mul_le_mul_of_nonneg_left hw hc
    rw [← abs_of_nonneg hc,← abs_mul] at hh
    rw [abs_of_nonneg hc] at hh
    refine (scale hn hh (by positivity)).trans_eq ?_
    rw [node_len,List.length_cons,List.length_append]
    ring

theorem log_bound {p N G : ℕ} (hp : 0 < p) (hn : p ≤ N) (hu : (N:ℝ) ≤ 2^G) :
    Real.log p ≤ G := by
  have hh : (p:ℝ) ≤ 2^G := (show (p:ℝ) ≤ N by exact_mod_cast hn).trans hu
  refine (Real.log_le_log (by positivity) hh).trans ?_
  rw [Real.log_pow]
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)

theorem second {F : Word → ℝ} {B : ℝ} {N G : ℕ}
    (ha : Anchor F) (h : Bounded F N 0 B) (hB : 0 ≤ B) (hu : (N:ℝ) ≤ 2^G)
    (w : Word) (hl : 0 < w.length) (hg : grade w ≤ N) :
    |F w-F [0]| ≤ w.length*(3*(B*(w.length+1+4*(G:ℝ)))) := by
  refine telescope ha (by positivity) (N:=N) ?_ w hl hg le_rfl
  intro z a b hgt hr
  refine (compare h hB [] z a b hgt).trans ?_
  have hp : a+b+1 ≤ N := by rw [node_grade] at hgt; omega
  have hu' := log_bound (Nat.succ_pos _) hp hu
  rw [price,zero_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ hB
  have hr' : ((node [] z (a+b+1)).length:ℝ) ≤ w.length := by exact_mod_cast hr
  linarith only [hr',hu']

#print axioms bound_second
#print axioms log_bound
#print axioms second
end EHReflect.Moments.Coupled
