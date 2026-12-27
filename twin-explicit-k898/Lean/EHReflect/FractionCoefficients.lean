import EHReflect.ReferenceSquare
import EHReflect.Words

/-! Algebra of the two complementary beta moments. All later identities retain the exact rank weight. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def tilt : ℝ := 3/4

theorem tilt_pos : 0 < tilt := by norm_num [tilt]
theorem tilt_le : tilt ≤ 1 := by norm_num [tilt]

def seq (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ((n:ℝ)+a)*seq a n/((n:ℝ)+1)

def u := seq tilt
def v := seq (1-tilt)

theorem un (i : ℕ) : ((i:ℝ)+1)*u (i+1) = ((i:ℝ)+tilt)*u i := by
  unfold u
  rw [seq,mul_div_cancel₀ _ (by positivity)]

theorem vn (j : ℕ) : ((j:ℝ)+1)*v (j+1) = ((j:ℝ)+1-tilt)*v j := by
  unfold v
  rw [seq,mul_div_cancel₀ _ (by positivity)]
  ring

def b (i j : ℕ) := ((i:ℝ)+1)*u (i+1)*v j/((i:ℝ)+j+1)

def left : ℕ → ℕ → ℝ
  | 0,_ => 0
  | i+1,j => b i j

def right : ℕ → ℕ → ℝ
  | _,0 => 0
  | i,j+1 => b i j

def pre : ℕ → ℝ
  | 0 => 0
  | j+1 => v j

theorem base (i : ℕ) : tilt*(∑ k ∈ range i, u k) = (i:ℝ)*u i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ,un]
    ring

theorem vstep (j : ℕ) : (j:ℝ)*v j = ((j:ℝ)-tilt)*pre j := by
  cases j with
  | zero => simp [pre]
  | succ j => rw [Nat.cast_succ,pre,vn]

theorem leftStep (i j : ℕ) : ((i:ℝ)+j)*left i j = (i:ℝ)*u i*v j := by
  cases i with
  | zero => simp [left]
  | succ i =>
    rw [left,b,Nat.cast_succ,add_right_comm (i:ℝ) 1,mul_div_cancel₀ _ (by positivity)]

theorem rightStep (i j : ℕ) : ((i:ℝ)+j)*right i j = ((i:ℝ)+tilt)*u i*pre j := by
  cases j with
  | zero => simp [right,pre]
  | succ j =>
    rw [right,b,Nat.cast_succ,pre,← add_assoc,mul_div_cancel₀ _ (by positivity),un]

theorem diagonal {i j : ℕ} (h : 0 < i+j) :
    left i j - right i j = u i*(v j-pre j) := by
  have hp : 0 < (i:ℝ)+j := by exact_mod_cast h
  apply mul_left_cancel₀ hp.ne'
  rw [mul_sub,leftStep,rightStep]
  linear_combination -(u i) * vstep j

theorem coefficient (i j : ℕ) :
    (i:ℝ)*left i j + (j:ℝ)*right i j = (i:ℝ)*u i*v j + tilt*u i*pre j := by
  rcases eq_zero_or_pos (i+j) with he|he
  · rw [show i=0 by omega,show j=0 by omega];simp [pre]
  have hl := leftStep i j
  linear_combination hl - (j:ℝ)*diagonal he - u i * vstep j

#print axioms un
#print axioms vn
#print axioms base
#print axioms leftStep
#print axioms rightStep
#print axioms diagonal
#print axioms coefficient
end EHReflect.Fractional
