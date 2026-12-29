import EHReflect.K91TreeTable
namespace EHReflect.Moments.Coupled
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem dpSmall180 (i : Fin 5) (p : Bool) : checkIntRow91 treeH91 treeI91 treeA91 treeC91 (i.val+180) p := by
  have h : ∀ (i : Fin 5) (p : Bool), checkIntRow91 treeH91 treeI91 treeA91 treeC91 (i.val+180) p := by decide +kernel
  exact h i p
#print axioms dpSmall180
end EHReflect.Moments.Coupled
