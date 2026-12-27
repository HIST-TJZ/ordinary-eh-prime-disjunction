import EHReflect.BalanceDepth

/-! Splitting the unmarked coordinate on a translated triangle. The parameter d is held fixed in its child. -/
noncomputable section
namespace EHReflect.Moments.Fold
open MeasureTheory Set Filter Topology Balanced

variable {b s C D d : ℝ} {f : Parts → ℝ} {z : Parts}

def child (f : Parts → ℝ) (s : ℝ) (z : Parts) (d u : ℝ) :=
  ∫ x in d..s-u, skew f (s-u) (u::z) x

theorem shift (s d : ℝ) (f : ℝ → ℝ) :
    (∫ x in (0:ℝ)..s-d, f (d+x)) = ∫ x in d..s, f x := by
  rw [intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel]

theorem pull (hf : AllTests f) (hz : inBox z) (hs : s ≤ 1) (hd : 0 ≤ d) (h : d ≤ s) :
    IntervalIntegrable (descended f s z) volume d s ∧
    IntervalIntegrable (child f s z d) volume 0 (s-d) ∧
    (∫ x in d..s, descended f s z x) = ∫ u in (0:ℝ)..s-d, child f s z d u := by
  let g := fun x u => skew f (s-u) (u::z) (d+x)
  have hm : Measurable (Function.uncurry g) := by
    have h₁ : Measurable (fun p : ℝ × ℝ => p.2::z) := mcons measurable_snd measurable_const
    have h₂ : Measurable (fun p : ℝ × ℝ => d+p.1) := measurable_const.add measurable_fst
    have h₃ : Measurable (fun p : ℝ × ℝ => s-p.2-(d+p.1)) :=
      (measurable_const.sub measurable_snd).sub h₂
    exact ((hf 0).meas.comp (mcons h₂ (mcons h₃ h₁))).sub
      ((hf 0).meas.comp (mcons h₃ (mcons h₂ h₁)))
  obtain ⟨B,_,hB⟩ := (hf (z.length+3)).bd
  obtain ⟨hj,hi,he⟩ := tri_inside (C:=B+B) (sub_nonneg.mpr h) hm (by
    intro x hx u hu
    have hx' : d+x ∈ Icc (0:ℝ) 1 := ⟨add_nonneg hd hx.1,by linarith [hx.2]⟩
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,by linarith [hu.2,hx.1]⟩
    have hy : s-u-(d+x) ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [hu.2],by linarith [hu.1,hx.1]⟩
    exact (abs_sub _ _).trans (add_le_add (hB _ rfl (((hz.cons hu').cons hy).cons hx'))
      (hB _ rfl (((hz.cons hu').cons hx').cons hy))))
  have h₁ : (fun x => ∫ u in (0:ℝ)..s-d-x, g x u) = fun x => descended f s z (d+x) := by
    funext x
    rw [show s-d-x=s-(d+x) by ring]
    rfl
  have h₂ : (fun u => ∫ x in (0:ℝ)..s-d-u, g x u) = child f s z d := by
    funext u
    rw [show s-d-u=s-u-d by ring]
    exact shift (s-u) d (skew f (s-u) (u::z))
  rw [h₂] at hi
  rw [h₁,h₂,shift] at he
  rw [h₁] at hj
  have h₃ := hj.comp_add_left (-d)
  simp only [sub_neg_eq_add,zero_add,sub_add_cancel,←add_assoc,add_neg_cancel] at h₃
  exact ⟨h₃,hi,he⟩

theorem cancel (f : Parts → ℝ) (s : ℝ) (z : Parts) :
    (∫ x in (0:ℝ)..s, skew f s z x) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=s) (skew f s z) s
  have he : (fun x => skew f s z (s-x)) = fun x => -skew f s z x := by
    funext x
    rw [skew,skew,sub_sub_cancel,neg_sub]
  rw [sub_self,sub_zero,he,intervalIntegral.integral_neg] at h
  linarith

theorem noBoundary (hf : AllTests f) (hz : inBox z) (hs : s ≤ 1) (hs' : 0 ≤ s) :
    (∫ x in (0:ℝ)..s, descended f s z x) = 0 := by
  rw [(pull hf hz hs (le_refl 0) hs').2.2]
  simp only [child,cancel,intervalIntegral.integral_zero]

#print axioms shift
#print axioms pull
#print axioms cancel
#print axioms noBoundary
end EHReflect.Moments.Fold
