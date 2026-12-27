import EHReflect.OppCover

/-! Transfer the singleton part of the retained row to the positive probe sum on the genuine prime row. -/
noncomputable section
namespace EHReflect.Resolution.Alternate
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo 

variable {D : Board} {z : Label} {m L a G q : ℕ} {d ρ : ℝ}

def focus (k : ℕ) (w : Pair) := Four.single (first w) * Q (Four.approximant k) (last w)

theorem focus_cont (k : ℕ) : Continuous (focus k) :=
  (single_cont.comp fst_cont).mul
    ((Q_cont (Four.profile_smooth _).continuous).comp snd_cont)

theorem point (b : Budget m L a G q) (hρ : Down 2 ρ (-L)) (hd : 0 < d)
    (hd' : d ≤ 1/12) (hb : Path.width (2^m) ≤ d) (hz : z ∈ D.table)
    (hs : Real.log 3 / D.L ≤ 1/2) (k : ℕ) :
    (trim ρ (D.switched d)).w z * focus k ((D.switched d).point z) ≤
      64 * ((D.front false).w z * tests m L a ((D.front false).point z)) := by
  have hf := D.front_pos false z hz
  have hh := tests_nn m L a ((D.front false).point z)
  have hu : 0 ≤ 64 * ((D.front false).w z * tests m L a ((D.front false).point z)) :=
    mul_nonneg (by norm_num) (mul_nonneg hf hh)
  by_cases hw : (trim ρ (D.switched d)).w z = 0
  · rwa [hw,zero_mul]
  let w := (D.switched d).point z
  let y := (D.front false).point z
  have hr : Retain ρ w := trim_retains ρ (D.switched d) z hz hw
  have he : (trim ρ (D.switched d)).w z = (D.switched d).w z := if_pos hr
  have hz' : (D.switched d).w z ≠ 0 := by rwa [← he]
  by_cases hy : (first w).length = 1
  · have hl : first w = D.Y false z := rfl
    have hj : last w = last y := rfl
    have hm : first y = D.B z := rfl
    obtain ⟨h₁,h₂⟩ := bridge hd hd' hz hs hz' (hl ▸ hy)
    have hs' : |(last y).sum-1| ≤ 1 :=
      (Board.Y_near hz true).trans (hs.trans (by norm_num))
    have h₃ := pays b hρ y (show ρ ≤ least (last y) from hr.1.trans (reverseFacing w).2.1)
      hs' (show Odd (last y).length from hr.2.2) (by rw [hm];exact hb.trans h₁)
    have h₄ : focus k w ≤ (2:ℝ)^(last y).length := by
      have ht : |Q (Four.approximant k) (last w)| ≤ (2:ℝ)^(last w).length :=
        approximant_Q k (reverseFacing w).1 le_rfl
      rw [focus,Four.single,rankOne,if_pos hy,mul_one]
      rw [← hj]
      linarith only [(abs_le.mp ht).2,show (0:ℝ) ≤ 2^(last w).length by positivity]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (h₄.trans h₃) (D.switch_pos hd hd' z hz)).trans
      ((mul_le_mul_of_nonneg_right h₂ (by positivity :
        0 ≤ 2 * tests m L a y)).trans_eq (by unfold y; ring))
  · change _ * focus k w ≤ _
    rw [focus,Four.single,rankOne,if_neg hy,mul_zero,zero_mul,mul_zero]
    exact hu

theorem compare (b : Budget m L a G q) (hρ : Down 2 ρ (-L)) (hd : 0 < d)
    (hd' : d ≤ 1/12) (hb : Path.width (2^m) ≤ d)
    (hs : Real.log 3 / D.L ≤ 1/2) (k : ℕ) :
    (trim ρ (D.switched d)).eval (focus k) ≤
      64 * (D.front false).eval (tests m L a) := by
  rw [Row.eval,Row.eval,mul_sum]
  exact sum_le_sum (s:=D.table) fun z hz => point b hρ hd hd' hb hz hs k

#print axioms focus_cont
#print axioms point
#print axioms compare

end EHReflect.Resolution.Alternate
