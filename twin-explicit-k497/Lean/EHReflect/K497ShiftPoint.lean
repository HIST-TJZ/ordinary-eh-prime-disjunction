import EHReflect.K497HighPointwise
import EHReflect.MirrorMove

/-! Pointwise reflection with a displacement equal to the individual list's deficit. -/
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {e : ℝ} {g : ℝ → ℝ}

theorem reflectOne : reflect 0 = narrow 0 := by
  rw [reflect,narrowZeroAt,sub_zero,sub_zero,show narrow 1=0 by unfold narrow;apply Four.profile_zero (by norm_num);norm_num]
  norm_num

theorem reflectSingleton {x : ℝ} (hx : 3/4≤x) : Q reflect [x]=Q narrow [x] := by
  rw [Q_single,Q_single,reflectOne,reflectZero (by linarith : 11/16≤x)]
  have h : narrow x=0 := by unfold narrow;apply Four.profile_zero (by norm_num);linarith
  rw [h]

theorem shiftCompare (h : ∀ x, HasDerivAt (narrow) (g x) x)
    (hc : Continuous g) (he : 0 < e) (he' : e ≤ 1/4)
    (l : Parts) (hl : |l.sum-1| ≤ e) :
    |Q (reflect) l| ≤ |Q (narrow) l| + ∫ z in (-e)..e, |diff l g z| := by
  have ht : |1-l.sum| ≤ e := (abs_sub_comm _ _).le.trans hl
  have hb := Mirror.move he ht h hc l
  have hn := (abs_nonneg _).trans hb
  have hu := (abs_sub_le (diff l (narrow) (1-l.sum)) (Q (narrow) l) 0)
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
      rw [reflectSingleton hx]
      exact le_add_of_nonneg_right hn
    | cons y l =>
      let s := x::y::l
      have hd : Q (reflect) s = (1/2:ℝ) * (Q (narrow) s +
          (-1:ℝ)^s.length * diff s (narrow) (1-s.sum)) := by
        unfold reflect Q s
        rw [diff_mul,diff_add,diff_add,diff_affine3,diff_reflect,sub_zero,zero_add]
      rw [hd,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      unfold s
      linarith only [hv,hn]

#print axioms reflectSingleton
#print axioms shiftCompare

end EHReflect.Resolution.K497
