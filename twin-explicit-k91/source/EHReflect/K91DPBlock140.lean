import EHReflect.K91TreeTable
namespace EHReflect.Moments.Coupled
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem dpBlock140 (i : Fin 20) (p : Bool) : checkIntRow91 treeH91 treeI91 treeA91 treeC91 (i.val+140) p := by
  have h : ∀ (i : Fin 20) (p : Bool), checkIntRow91 treeH91 treeI91 treeA91 treeC91 (i.val+140) p := by decide +kernel
  exact h i p
#print axioms dpBlock140
end EHReflect.Moments.Coupled
