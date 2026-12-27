import EHReflect.PowerDomain

/-! Changing the polynomial centre from the actual total t to
y=t+e costs at most 6e/h times the full difference, when t is
at least h. The proof uses positivity and the exact low ranks. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology

def Clamped (a u v : ℝ) := u ≤ v ∧ v ≤ (1+a)*u

variable {a h e t : ℝ}

theorem quad_one (ha : 0 ≤ a) (ht : 0 ≤ t) (he : 0 ≤ e) (hl : e ≤ a*t) :
    Clamped (6*a) (t^2) ((t+e)^2-e^2) := by
  constructor
  · nlinarith [mul_nonneg ht he]
  · nlinarith only [mul_le_mul_of_nonneg_left hl ht,mul_nonneg ha (sq_nonneg t)]

theorem cube_one (ht : 0 ≤ t) (he : 0 ≤ e) (he' : e ≤ t) (hl : e ≤ a*t) :
    Clamped (6*a) (t^3) ((t+e)^3-e^3) := by
  have h₁ := mul_nonneg ht (sq_nonneg e)
  have h₂ := mul_nonneg (sq_nonneg t) he
  constructor
  · nlinarith only [h₁,h₂]
  · nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg t),
      mul_le_mul_of_nonneg_left he' (mul_nonneg ht he)]

theorem cube_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 ≤ e) (hl : e ≤ a*(x+y)) :
    Clamped (6*a) (3*(x+y)*x*y) (3*(x+y+2*e)*x*y) := by
  have hh := mul_nonneg hx hy
  exact ⟨by nlinarith only [mul_nonneg he hh],
    by nlinarith only [mul_le_mul_of_nonneg_right hl hh,mul_nonneg he hh]⟩

theorem Clamped.same (ha : 0 ≤ a) (ht : 0 ≤ t) : Clamped (6*a) t t :=
  ⟨le_rfl,le_mul_of_one_le_left ht (le_add_of_nonneg_right (by positivity))⟩

theorem comparison_quad {l : Parts} (hp : posList l) (ha : 0 ≤ a)
    (he : 0 ≤ e) (hl : e ≤ a*l.sum) (ht : 0 < l.sum) :
    Clamped (6*a) (Q (complete 2 l.sum) l) (Q (complete 2 (l.sum+e)) l) := by
  rw [Q_quadratic]
  rcases l with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩
  · simp at ht
  · simp only [List.sum_cons,List.sum_nil,add_zero] at hl ht
    convert quad_one ha ht.le he hl using 1
    simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil]
    ring
  · have hx := (hp x (by simp)).le
    have hy := (hp y (by simp)).le
    convert Clamped.same ha (show 0 ≤ 2*x*y by positivity) using 1
    simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil]
    ring
  · rw [Q,quadratic_zero]
    exact Clamped.same ha le_rfl

theorem comparison_cube {l : Parts} (hp : posList l) (ha : 0 ≤ a)
    (he : 0 ≤ e) (hl : e ≤ a*l.sum) (ht : 0 < l.sum) (hu : e ≤ l.sum) :
    Clamped (6*a) (Q (complete 3 l.sum) l) (Q (complete 3 (l.sum+e)) l) := by
  rw [Q_cubic]
  rcases l with _|⟨x,_|⟨y,_|⟨z,_|⟨w,l⟩⟩⟩⟩
  · simp at ht
  · simp only [List.sum_cons,List.sum_nil,add_zero] at hl ht hu
    convert cube_one ht.le he hu hl using 1
    simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil]
    ring
  · simp only [List.sum_cons,List.sum_nil,add_zero] at hl
    convert cube_two (hp x (by simp)).le (hp y (by simp)).le he hl using 1
    simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil]
    ring
  · have hx := (hp x (by simp)).le
    have hy := (hp y (by simp)).le
    have hz := (hp z (by simp)).le
    convert Clamped.same ha (show 0 ≤ 6*x*y*z by positivity) using 1
    simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil]
    ring
  · rw [Q,cubic_zero]
    exact Clamped.same ha le_rfl

#print axioms comparison_quad
#print axioms comparison_cube
end EHReflect.Arithmetic
