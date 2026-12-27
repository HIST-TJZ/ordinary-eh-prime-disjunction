import EHReflect.MarginConclusion

/-! A derivative bound on the sampled first differences uses only the first two ordinary derivatives. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Set
open scoped ContDiff

open Moments Grid

variable {f : ℝ → ℝ} {d i j : ℕ} {B : ℝ}

structure Bend (f : ℝ → ℝ) (B : ℝ) : Prop where
  first : ∀ x, HasDerivAt f (deriv f x) x
  second : Slope (deriv f) B

theorem Bend.gap (h : Bend f B) (hd : 0 < d) (hi : j+i < d) :
    |changeBy d (sample d f) (j+i) - changeBy d (sample d f) j| ≤ B*(i/d) := by
  let t := (i:ℝ)/d
  let g := fun x => f (x+t) - f x
  have hg (z : ℝ) : HasDerivAt g (deriv f (z+t)-deriv f z) z := by
    have h₁ := (h.first (z+t)).comp z ((hasDerivAt_id' z).add_const t)
    rw [mul_one] at h₁
    exact h₁.sub (h.first z)
  have hd' : (0:ℝ) < d := by positivity
  have hs : (j:ℝ)/d < (j:ℝ)/d+1/d := lt_add_of_pos_right _ (by positivity)
  obtain ⟨z,hz,he⟩ := slope_between hg hs
  have ht : 0 ≤ t := by unfold t;positivity
  have hl : 0 ≤ z := le_trans (by positivity) hz.1.le
  have hu : z+t ≤ 1 := by
    refine (add_le_add hz.2.le le_rfl).trans ?_
    unfold t
    rw [← add_div,← add_div,div_le_one hd']
    exact_mod_cast (show j+1+i ≤ d by omega)
  have hw := lipschitz h.second.1 h.second.2 ⟨hl,by linarith⟩ ⟨add_nonneg hl ht,hu⟩
  rw [add_sub_cancel_left,abs_of_nonneg ht] at hw
  have hx : changeBy d (sample d f) (j+i) - changeBy d (sample d f) j =
      deriv f (z+t) - deriv f z := by
    have he' : g ((j:ℝ)/d+1/d)-g ((j:ℝ)/d) =
        (deriv f (z+t)-deriv f z) * (1/d) := by rwa [add_sub_cancel_left] at he
    have he'' : (d:ℝ)*(g ((j:ℝ)/d+1/d)-g ((j:ℝ)/d)) =
        deriv f (z+t)-deriv f z := by rw [he'];field_simp
    rw [← he'']
    simp only [changeBy,sample,g,t,Nat.cast_add,Nat.cast_one,add_div]
    ring_nf
  exact hx ▸ hw

theorem Bend.next (h : Bend f B) (hd : 2 ≤ d) :
    ∀ i, i+1 < d →
      |changeBy (d-1) (changeBy d (sample d f)) i| ≤ B := by
  intro i hi
  have hh := h.gap (by omega : 0 < d) hi
  have hb : 0 ≤ B := (abs_nonneg _).trans (h.second.2 0 (by simp))
  rw [changeBy,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_one,mul_left_comm,← mul_div_assoc,mul_one]
  exact mul_le_of_le_one_right hb ((div_le_one (by positivity : (0:ℝ) < d)).mpr
    (Nat.cast_le.mpr (by omega)))

theorem Bend.miss (h : Bend f B) (hd : 2 ≤ d) : Bend (Grid.miss d f) (2*B) := by
  obtain ⟨l,rfl⟩ : ∃ l, d=l+2 := ⟨d-2,by omega⟩
  have h₁ (x : ℝ) := (h.first x).sub (curve_deriv (l+1) (sample (l+2) f) x)
  have h₂ : deriv (Grid.miss (l+2) f) = fun x =>
      deriv f x - curve (l+1) (changeBy (l+2) (sample (l+2) f)) x := by
    funext x
    exact (h₁ x).deriv
  refine ⟨fun x => by rw [h₂]; exact h₁ x,?_⟩
  rw [h₂]
  have h₃ (x : ℝ) := (h.second.1 x).sub (curve_deriv l
    (changeBy (l+2) (sample (l+2) f)) x)
  refine ⟨fun x => by rw [(h₃ x).deriv];exact h₃ x,?_⟩
  intro x hx
  rw [(h₃ x).deriv,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h.second.2 x hx)
    (curve_abs hx fun i hi => h.next hd i (by omega)))

#print axioms Bend.gap
#print axioms Bend.next
#print axioms Bend.miss

end EHReflect.Resolution.Radius
