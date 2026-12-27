import EHReflect.GridContract

/-! An explicit level for the localized quotient estimate. -/
noncomputable section
namespace StandardProblem

def localizeLevel : ℝ := 1 - 1/((2^62018:ℕ):ℝ)

end StandardProblem
