import EHReflect.K91SlabData
namespace EHReflect.Resolution.K91
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
example : (824632147970:ℚ) ≤ (3:ℚ)/slabW 0 := by decide +kernel
example : (slabN 0:ℚ) ≤ (slabC 0:ℚ)/slabW 0 := by
  change (824632147970:ℚ) ≤ (3:ℚ)/slabW 0
  decide +kernel
example : slabLow 0 3 824632147970≤(32016050:ℚ)/10^24 := by decide +kernel
end EHReflect.Resolution.K91
