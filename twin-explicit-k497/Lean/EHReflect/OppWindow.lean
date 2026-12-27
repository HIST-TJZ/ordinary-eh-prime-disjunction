import EHReflect.LocalConclusion

/-! Compare the exact semiprime payment with the forward prime weight, including both endpoints. -/
noncomputable section
namespace EHReflect.Resolution.Alternate
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo 

variable {D : Board} {z : Label} {d : ℝ}

theorem window {t : Parts} (hd : 0 < d) (hd' : d ≤ 1/12)
    (ht : t.length = 2) (hs : |t.sum-1| ≤ 1/2) (hp : payment d t ≠ 0) :
    d ≤ least t ∧ 2*t.prod*payment d t / switchWindow d ≤ 16 := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, t = [x,y] := by
    rcases t with _ | ⟨x,_ | ⟨y,_ | ⟨z,l⟩⟩⟩ <;> simp_all
  rw [payment_eq hd hd'] at hp ⊢
  have hx : firstVal [x,y] ∈ Ioc d (2*d) :=
    Classical.byContradiction fun h => hp (indicator_of_not_mem h _)
  rw [indicator_of_mem hx]
  change x ∈ Ioc d (2*d) at hx
  change d ≤ least [x,y] ∧ 2*[x,y].prod*(1-2*x) / switchWindow d ≤ 16
  have h₁ := hx.1
  have h₂ := hx.2
  simp only [List.sum_cons,List.sum_nil,add_zero] at hs
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  have hy : d ≤ y := by linarith only [hl,h₂,hd']
  refine ⟨(least_ge (show d ≤ 1 by linarith)).mpr ?_,?_⟩
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact h₁.le
    · exact hy
  · rw [div_le_iff₀ (switchWindow_bounds hd hd').1,List.prod_cons,List.prod_singleton]
    have hx' := hd.trans h₁
    have hy' := hd.trans_le hy
    have he := mul_le_mul h₂ (show y ≤ 2 by linarith) hy'.le (by positivity)
    have he' := mul_le_of_le_one_right (by positivity : 0 ≤ 2*(x*y))
      (show 1-2*x ≤ 1 by linarith)
    linarith only [he,he',hd,(switchWindow_bounds hd hd').2.1]

theorem bridge (hd : 0 < d) (hd' : d ≤ 1/12) (hz : z ∈ D.table)
    (hs : Real.log 3 / D.L ≤ 1/2)
    (hw : (D.switched d).w z ≠ 0) (hy : (D.Y false z).length = 1) :
    d ≤ least (D.B z) ∧ (D.switched d).w z ≤ 32*(D.front false).w z := by
  have he : (D.B z).length = 2 := by
    by_contra hn
    exact hw (by simp [Board.switched,Board.switchPay,hn])
  have hp : payment d (D.B z) ≠ 0 := by
    intro hn
    exact hw (by simp [Board.switched,Board.switchPay,hn])
  obtain ⟨h₁,h₂⟩ := window hd hd' he ((Board.B_near hz).trans hs) hp
  have h₃ : 1/2 ≤ (D.Y false z).prod := by
    have hh := (Board.Y_near hz false).trans hs
    generalize D.Y false z = t at hh hy ⊢
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hy
    simp only [List.sum_singleton,List.prod_singleton] at hh ⊢
    linarith only [(abs_le.mp hh).1]
  refine ⟨h₁,?_⟩
  have hh := mul_le_mul_of_nonneg_left
    (h₂.trans (show 16 ≤ 32*(D.Y false z).prod by linarith only [h₃]))
    (mul_nonneg (D.norm_nonneg z.1) (Board.L_pos hz).le)
  change D.switchPay d z ≤ 32*D.frontPay false z
  rw [Board.switchPay,if_pos he,Board.frontPay,if_pos hy]
  convert hh using 1 <;> ring

#print axioms window
#print axioms bridge

end EHReflect.Resolution.Alternate
