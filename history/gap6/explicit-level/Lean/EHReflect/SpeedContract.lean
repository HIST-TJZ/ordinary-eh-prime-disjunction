import EHReflect.OneContract

/-! An explicit level for the fourth-moment transfer. -/
noncomputable section
namespace StandardProblem

def fourthLevel : ℝ := 1 - 1/((2^(2^53):ℕ):ℝ)

end StandardProblem
