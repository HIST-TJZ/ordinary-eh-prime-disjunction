import EHReflect.K91DPTable
namespace EHReflect.Moments.Coupled
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row260 : checkRowQ91 tableAlpha91 tableA91 tableC91 260 true := by decide +kernel
#print axioms row260
end EHReflect.Moments.Coupled
