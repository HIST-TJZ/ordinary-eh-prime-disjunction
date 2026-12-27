import EHReflect.Batches
import EHReflect.ShortProfile
import EHReflect.PulseMass

/-! Retain the unmarked square as well as all the marked terms.
All coefficients are bounded independently of the mark scale. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit

def tilted (X : ℕ) (s : ℝ) (F : ℝ → ℝ) (p : ℕ) :=
  if p = 1 then F else quotientStep F (coord X p/s)

def boost (X : ℕ) (a s : ℝ) (F : ℝ → ℝ) : Batch where
  K := points X a
  pay := pulse X a
  slot := fun p => Lane.squared (rescale s (tilted X s F p))

variable {X p : ℕ} {B a s w : ℝ} {F : ℝ → ℝ}

theorem tilt_info (h : ShortProfile B s w F) (hw : Window X (pre X)) (hs : Sized X s)
    (hp : p ∈ points X a) :
    ((boost X a s F).slot p).Controls (B^2) (2*w) ∧
    0 ≤ Test.norm X ((boost X a s F).slot p) ∧
    Test.norm X ((boost X a s F).slot p) ≤ sqConst B/s := by
  simp only [boost,tilted]
  rcases mem_insert.mp hp with rfl|ht
  · rw [if_pos rfl]
    exact ⟨h.scaled,scaled_norm hw hs h.ends (lower_cost h.small)⟩
  have hp' := (upto_mem.mp ht).1
  have hn := (prime_large _ _ _ hp').ne_one
  have hc := div_pos (coord_range hw.log_pos hp').1 h.pos
  rw [if_neg hn]
  exact ⟨h.step_ctrl hc,scaled_norm hw hs (h.step_end hc) (h.small.quotient hc)⟩

theorem boost_ready (h : ShortProfile B s w F) (hw : Window X (pre X)) (hs : Sized X s)
    (ha : 0 < a) : (boost X a s F).Ready X (B^2) (a+2*w) (3*(sqConst B/s)) := by
  refine ⟨points_subset _ _,sq_nonneg _,?_,?_,?_⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := pulse_coords hw.log_pos ha hp
    refine ⟨B^2,2*w,(tilt_info h hw hs hp).1,?_,add_le_add_right h₂ _⟩
    change |pulse X a p| * _ ≤ _
    rw [abs_of_nonneg (pulse_nn _ _ _)]
    exact mul_le_of_le_one_left (sq_nonneg _) h₁
  · exact sum_nonneg fun p hp => mul_nonneg
      (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg p)) (pulse_nn _ _ _))
      (tilt_info h hw hs hp).2.1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (point_mass hw.log_pos ha)
      (div_nonneg (by unfold sqConst; positivity : 0 ≤ sqConst B) hs.pos.le))
    rw [sum_mul]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (tilt_info h hw hs hp).2.2 (mul_nonneg (by positivity) (pulse_nn _ _ _))

#print axioms boost_ready
end EHReflect.Arithmetic
