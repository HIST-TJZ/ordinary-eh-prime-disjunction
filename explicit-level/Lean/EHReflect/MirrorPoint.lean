import EHReflect.MirrorBasic
import EHReflect.MirrorMove

/-! Pointwise reflection with a displacement equal to the individual list's deficit. -/
noncomputable section
namespace EHReflect.Resolution.Mirror
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {j k : ℕ} {e : ℝ} {g : ℝ → ℝ}

theorem symOne (j : ℕ) : sym j 0 = approximant j 0 := by
  have hu := Four.width_le j
  rw [sym,dual,approximant,Four.profile_linear (Four.width_pos _) (by linarith only [hu]),
    Four.profile_zero (Four.width_pos _) (by linarith only [Four.width_pos j])]
  ring

theorem symSingleton (j : ℕ) {x : ℝ} (hx : 3/4 ≤ x) :
    Q (sym j) [x] = Q (approximant j) [x] := by
  rw [Q_single,Q_single,symOne,symZero _ (by unfold wide;linarith only [hx,Four.width_le j]),
    approximant,Four.profile_zero (Four.width_pos j) (v:=x) (by linarith only [hx,Four.width_pos j])]

theorem compare (h : ∀ x, HasDerivAt (approximant j) (g x) x)
    (hc : Continuous g) (he : 0 < e) (he' : e ≤ 1/4)
    (l : Parts) (hl : |l.sum-1| ≤ e) :
    |Q (sym j) l| ≤ |Q (approximant j) l| + ∫ z in (-e)..e, |diff l g z| := by
  have ht : |1-l.sum| ≤ e := (abs_sub_comm _ _).le.trans hl
  have hb := move he ht h hc l
  have hn := (abs_nonneg _).trans hb
  have hu := (abs_sub_le (diff l (approximant j) (1-l.sum)) (Q (approximant j) l) 0)
  rw [sub_zero,sub_zero] at hu
  have hv := hu.trans (add_le_add_right hb _)
  cases l with
  | nil => simp only [List.sum_nil,zero_sub,abs_neg,abs_one] at hl;linarith
  | cons x l =>
    cases l with
    | nil =>
      have hx : 3/4 ≤ x := by
        simp only [List.sum_cons,List.sum_nil,add_zero] at hl
        linarith only [(abs_le.mp hl).1,he']
      rw [symSingleton j hx]
      exact le_add_of_nonneg_right hn
    | cons y l =>
      let s := x::y::l
      have hd : Q (sym j) s = (1/2:ℝ) * (Q (approximant j) s +
          (-1:ℝ)^s.length * diff s (approximant j) (1-s.sum)) := by
        unfold sym dual Q s
        rw [diff_mul,diff_add,diff_add,diff_affine3,diff_reflect,sub_zero,zero_add]
      rw [hd,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      unfold s
      linarith only [hv,hn]

#print axioms symSingleton
#print axioms compare

end EHReflect.Resolution.Mirror
