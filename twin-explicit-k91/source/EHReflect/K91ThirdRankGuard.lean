import EHReflect.K91SlabReal
noncomputable section
namespace EHReflect.Resolution.K91

/-- The exact certified shell grade has three units more slack than
    required by the frozen mixed-third rank-locality interface. -/
theorem slabThirdRankGuard (j : ℕ) (hj : j < 52) :
    50*(f:ℝ)*((slabN j:ℝ)+401) ≤ 1 := by
  have hg := slabGrade j hj
  push_cast at hg
  have hh : ((slabN j:ℚ)+401) < 1/(50*f) := by
    apply lt_trans _ hg
    norm_num <;> linarith
  have hf : 0 < 50*f := by norm_num [f]
  have hp := (lt_div_iff₀ hf).mp hh
  have hq : 50*f*((slabN j:ℚ)+401) ≤ 1 := by
    rw [mul_comm]
    exact hp.le
  exact_mod_cast hq

#print axioms slabThirdRankGuard
end EHReflect.Resolution.K91
