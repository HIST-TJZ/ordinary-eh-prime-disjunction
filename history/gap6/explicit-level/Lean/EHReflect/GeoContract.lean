import EHReflect.OneContract

/-! An explicit level for the positive geometric polynomial argument. -/
noncomputable section
namespace StandardProblem

def polynomialLevel : ℝ := 1 - 1/((2^(2^62):ℕ):ℝ)

end StandardProblem
