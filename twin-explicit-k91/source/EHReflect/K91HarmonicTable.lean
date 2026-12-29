import EHReflect.K91TreeTable
namespace EHReflect.Moments.Coupled
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem harmonicHstep91 : ∀ i : Fin 260, ((i.val+1:ℕ):ℤ)*(treeH91 (i.val+1)-treeH91 i.val) ≥ scaleInt91 := by decide +kernel

theorem harmonicH91 (k : ℕ) (hk : k≤260) :
    harmonicQ91 k ≤ (treeH91 k:ℚ)/scaleInt91 := by
  induction k with
  | zero => norm_num [harmonicQ91,treeH91,scaleInt91]
  | succ k ih =>
    have h := harmonicHstep91 ⟨k,by omega⟩
    have hq : ((k:ℚ)+1)*((treeH91 (k+1):ℚ)-treeH91 k) ≥ scaleInt91 := by exact_mod_cast h
    have hh := ih (by omega)
    have hh' : 1/((k:ℚ)+1) ≤ ((treeH91 (k+1):ℚ)-treeH91 k)/scaleInt91 := by
      apply (div_le_div_iff₀ (by positivity) (show (0:ℚ)<scaleInt91 by norm_num [scaleInt91])).mpr
      linarith only [hq]
    simp only [harmonicQ91, Nat.cast_add,Nat.cast_one]
    rw [sub_div] at hh'
    linarith only [hh,hh']

#print axioms harmonicH91
end EHReflect.Moments.Coupled
