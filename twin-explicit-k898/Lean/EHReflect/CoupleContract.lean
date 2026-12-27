import EHReflect.FoldContract

/-! An explicit level for the prescribed-cut estimate. -/
noncomputable section
namespace StandardProblem

def couplingLevel : ℝ := 1 - 1/((2^163714:ℕ):ℝ)

end StandardProblem
