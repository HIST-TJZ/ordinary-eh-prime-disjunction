import EHReflect.OneContract

/-! A single number, specified using natural powers, the real cast and
division only. This statement depends on no project proof module. -/
namespace StandardProblem
noncomputable section

def towerLevel : ℝ := 1 - 1/((2^(2^(2^(2^37))):ℕ):ℝ)

def TowerClaim : Prop := FixedResult towerLevel

end
end StandardProblem
