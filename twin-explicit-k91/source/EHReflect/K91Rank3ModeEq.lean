import EHReflect.K91Rank3Abs
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit
theorem rank3_mode_eval_eq91 (X : ℕ) (d : ℝ) (G : ℝ→ℝ) :
    ((Mode.reverse false d).row (board X)).eval
      (fun z=>anyRankAbs91 3 G ((Mode.reverse false d).a z) ((Mode.reverse false d).c z)) =
    ((board X).switched d).eval (fun z=>anyRankAbs91 3 G (first z) (last z)) := by
  rfl
#print axioms rank3_mode_eval_eq91
end EHReflect.Arithmetic
