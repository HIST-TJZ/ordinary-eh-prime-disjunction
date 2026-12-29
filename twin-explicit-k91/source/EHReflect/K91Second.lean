import EHReflect.K91First
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
theorem bound_second91 {G E : Word → ℝ} {N : ℕ} {δ : ℝ}
    (he : Anchor E) (hδ : 0 ≤ δ) (hg : Source G E N)
    (h : Bounded E N ((N:ℝ)*δ) 0) :
    ∀ l r p, grade (node l r p) ≤ N →
      |jump (corrected G (E [0])) l r p| ≤
        2*(N:ℝ)^2*δ*((node l r p).length-1 : ℝ) := by
  intro l r p hn
  cases p with
  | zero => rw [jump_zero,abs_zero]; 
            have hh : (1:ℝ) ≤ (node l r 0).length := by
              exact_mod_cast (by rw [node_len]; omega : 1 ≤ (node l r 0).length)
            exact mul_nonneg (by positivity) (sub_nonneg.mpr hh)
  | succ n =>
    have hs := reduced_stats l r n
    change grade (parent l r n) ≤ N at hn
    have hw := first91 he h (by positivity) _ hs.1 (by omega)
    obtain ⟨hc,_⟩ := coeff_bounds l r n N hn
    rw [jump_succ,corrected_split,hg l r n hn,mul_comm (E [0]),← mul_sub]
    have hh := mul_le_mul_of_nonneg_left hw hc
    rw [← abs_of_nonneg hc,← abs_mul] at hh
    rw [abs_of_nonneg hc] at hh
    have hr   : (1:ℝ) ≤ (n::(l++r)).length := by exact_mod_cast hs.1
    refine (scale hn hh (mul_nonneg (by positivity) (sub_nonneg.mpr hr))).trans_eq ?_
    rw [node_len,List.length_cons,List.length_append]
    ring
#print axioms bound_second91
end EHReflect.Moments.Coupled
