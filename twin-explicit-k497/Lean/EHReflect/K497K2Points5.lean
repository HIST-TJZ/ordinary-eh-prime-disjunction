import EHReflect.K497K2SlopeData
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Interval
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem slope_100 : (-1315969:ℝ)/1048576≤normalizedSlope (zMid 100:ℝ) ∧
    normalizedSlope (zMid 100:ℝ)≤(-1315933:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 100)) (k:=0) (r:=(800 / 39999:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1315969:ℚ)/1048576≤slopeLo (zMid 100) 0 (800 / 39999:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 100) 0 (800 / 39999:ℚ)≤(-1315933:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1315969:ℝ)/1048576≤(slopeLo (zMid 100) 0 (800 / 39999:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_101 : (-1326241:ℝ)/1048576≤normalizedSlope (zMid 101:ℝ) ∧
    normalizedSlope (zMid 101:ℝ)≤(-1326202:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 101)) (k:=0) (r:=(2400 / 39991:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1326241:ℚ)/1048576≤slopeLo (zMid 101) 0 (2400 / 39991:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 101) 0 (2400 / 39991:ℚ)≤(-1326202:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1326241:ℝ)/1048576≤(slopeLo (zMid 101) 0 (2400 / 39991:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_102 : (-1336296:ℝ)/1048576≤normalizedSlope (zMid 102:ℝ) ∧
    normalizedSlope (zMid 102:ℝ)≤(-1336254:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 102)) (k:=0) (r:=(160 / 1599:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1336296:ℚ)/1048576≤slopeLo (zMid 102) 0 (160 / 1599:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 102) 0 (160 / 1599:ℚ)≤(-1336254:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1336296:ℝ)/1048576≤(slopeLo (zMid 102) 0 (160 / 1599:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_103 : (-1346128:ℝ)/1048576≤normalizedSlope (zMid 103:ℝ) ∧
    normalizedSlope (zMid 103:ℝ)≤(-1346082:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 103)) (k:=0) (r:=(5600 / 39951:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1346128:ℚ)/1048576≤slopeLo (zMid 103) 0 (5600 / 39951:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 103) 0 (5600 / 39951:ℚ)≤(-1346082:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1346128:ℝ)/1048576≤(slopeLo (zMid 103) 0 (5600 / 39951:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_104 : (-1355727:ℝ)/1048576≤normalizedSlope (zMid 104:ℝ) ∧
    normalizedSlope (zMid 104:ℝ)≤(-1355679:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 104)) (k:=0) (r:=(7200 / 39919:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1355727:ℚ)/1048576≤slopeLo (zMid 104) 0 (7200 / 39919:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 104) 0 (7200 / 39919:ℚ)≤(-1355679:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1355727:ℝ)/1048576≤(slopeLo (zMid 104) 0 (7200 / 39919:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_105 : (-1365087:ℝ)/1048576≤normalizedSlope (zMid 105:ℝ) ∧
    normalizedSlope (zMid 105:ℝ)≤(-1365036:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 105)) (k:=0) (r:=(8800 / 39879:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1365087:ℚ)/1048576≤slopeLo (zMid 105) 0 (8800 / 39879:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 105) 0 (8800 / 39879:ℚ)≤(-1365036:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1365087:ℝ)/1048576≤(slopeLo (zMid 105) 0 (8800 / 39879:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_106 : (-1374196:ℝ)/1048576≤normalizedSlope (zMid 106:ℝ) ∧
    normalizedSlope (zMid 106:ℝ)≤(-1374144:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 106)) (k:=0) (r:=(10400 / 39831:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1374196:ℚ)/1048576≤slopeLo (zMid 106) 0 (10400 / 39831:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 106) 0 (10400 / 39831:ℚ)≤(-1374144:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1374196:ℝ)/1048576≤(slopeLo (zMid 106) 0 (10400 / 39831:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_107 : (-1383044:ℝ)/1048576≤normalizedSlope (zMid 107:ℝ) ∧
    normalizedSlope (zMid 107:ℝ)≤(-1382990:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 107)) (k:=0) (r:=(480 / 1591:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1383044:ℚ)/1048576≤slopeLo (zMid 107) 0 (480 / 1591:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 107) 0 (480 / 1591:ℚ)≤(-1382990:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1383044:ℝ)/1048576≤(slopeLo (zMid 107) 0 (480 / 1591:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_108 : (-1391618:ℝ)/1048576≤normalizedSlope (zMid 108:ℝ) ∧
    normalizedSlope (zMid 108:ℝ)≤(-1391562:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 108)) (k:=0) (r:=(13600 / 39711:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1391618:ℚ)/1048576≤slopeLo (zMid 108) 0 (13600 / 39711:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 108) 0 (13600 / 39711:ℚ)≤(-1391562:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1391618:ℝ)/1048576≤(slopeLo (zMid 108) 0 (13600 / 39711:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_109 : (-1399904:ℝ)/1048576≤normalizedSlope (zMid 109:ℝ) ∧
    normalizedSlope (zMid 109:ℝ)≤(-1399846:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 109)) (k:=0) (r:=(15200 / 39639:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1399904:ℚ)/1048576≤slopeLo (zMid 109) 0 (15200 / 39639:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 109) 0 (15200 / 39639:ℚ)≤(-1399846:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1399904:ℝ)/1048576≤(slopeLo (zMid 109) 0 (15200 / 39639:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_110 : (-1407887:ℝ)/1048576≤normalizedSlope (zMid 110:ℝ) ∧
    normalizedSlope (zMid 110:ℝ)≤(-1407828:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 110)) (k:=0) (r:=(16800 / 39559:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1407887:ℚ)/1048576≤slopeLo (zMid 110) 0 (16800 / 39559:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 110) 0 (16800 / 39559:ℚ)≤(-1407828:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1407887:ℝ)/1048576≤(slopeLo (zMid 110) 0 (16800 / 39559:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_111 : (-1415550:ℝ)/1048576≤normalizedSlope (zMid 111:ℝ) ∧
    normalizedSlope (zMid 111:ℝ)≤(-1415491:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 111)) (k:=0) (r:=(18400 / 39471:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1415550:ℚ)/1048576≤slopeLo (zMid 111) 0 (18400 / 39471:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 111) 0 (18400 / 39471:ℚ)≤(-1415491:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1415550:ℝ)/1048576≤(slopeLo (zMid 111) 0 (18400 / 39471:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_112 : (-1422876:ℝ)/1048576≤normalizedSlope (zMid 112:ℝ) ∧
    normalizedSlope (zMid 112:ℝ)≤(-1422816:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 112)) (k:=0) (r:=(32 / 63:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1422876:ℚ)/1048576≤slopeLo (zMid 112) 0 (32 / 63:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 112) 0 (32 / 63:ℚ)≤(-1422816:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1422876:ℝ)/1048576≤(slopeLo (zMid 112) 0 (32 / 63:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_113 : (-1429846:ℝ)/1048576≤normalizedSlope (zMid 113:ℝ) ∧
    normalizedSlope (zMid 113:ℝ)≤(-1429785:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 113)) (k:=0) (r:=(21600 / 39271:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1429846:ℚ)/1048576≤slopeLo (zMid 113) 0 (21600 / 39271:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 113) 0 (21600 / 39271:ℚ)≤(-1429785:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1429846:ℝ)/1048576≤(slopeLo (zMid 113) 0 (21600 / 39271:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_114 : (-1436438:ℝ)/1048576≤normalizedSlope (zMid 114:ℝ) ∧
    normalizedSlope (zMid 114:ℝ)≤(-1436377:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 114)) (k:=0) (r:=(23200 / 39159:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1436438:ℚ)/1048576≤slopeLo (zMid 114) 0 (23200 / 39159:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 114) 0 (23200 / 39159:ℚ)≤(-1436377:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1436438:ℝ)/1048576≤(slopeLo (zMid 114) 0 (23200 / 39159:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_115 : (-1442632:ℝ)/1048576≤normalizedSlope (zMid 115:ℝ) ∧
    normalizedSlope (zMid 115:ℝ)≤(-1442571:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 115)) (k:=0) (r:=(24800 / 39039:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1442632:ℚ)/1048576≤slopeLo (zMid 115) 0 (24800 / 39039:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 115) 0 (24800 / 39039:ℚ)≤(-1442571:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1442632:ℝ)/1048576≤(slopeLo (zMid 115) 0 (24800 / 39039:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_116 : (-1448404:ℝ)/1048576≤normalizedSlope (zMid 116:ℝ) ∧
    normalizedSlope (zMid 116:ℝ)≤(-1448342:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 116)) (k:=0) (r:=(26400 / 38911:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1448404:ℚ)/1048576≤slopeLo (zMid 116) 0 (26400 / 38911:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 116) 0 (26400 / 38911:ℚ)≤(-1448342:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1448404:ℝ)/1048576≤(slopeLo (zMid 116) 0 (26400 / 38911:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_117 : (-1453729:ℝ)/1048576≤normalizedSlope (zMid 117:ℝ) ∧
    normalizedSlope (zMid 117:ℝ)≤(-1453668:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 117)) (k:=0) (r:=(1120 / 1551:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1453729:ℚ)/1048576≤slopeLo (zMid 117) 0 (1120 / 1551:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 117) 0 (1120 / 1551:ℚ)≤(-1453668:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1453729:ℝ)/1048576≤(slopeLo (zMid 117) 0 (1120 / 1551:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_118 : (-1458583:ℝ)/1048576≤normalizedSlope (zMid 118:ℝ) ∧
    normalizedSlope (zMid 118:ℝ)≤(-1458522:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 118)) (k:=0) (r:=(29600 / 38631:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1458583:ℚ)/1048576≤slopeLo (zMid 118) 0 (29600 / 38631:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 118) 0 (29600 / 38631:ℚ)≤(-1458522:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1458583:ℝ)/1048576≤(slopeLo (zMid 118) 0 (29600 / 38631:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_119 : (-1462938:ℝ)/1048576≤normalizedSlope (zMid 119:ℝ) ∧
    normalizedSlope (zMid 119:ℝ)≤(-1462877:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 119)) (k:=0) (r:=(31200 / 38479:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1462938:ℚ)/1048576≤slopeLo (zMid 119) 0 (31200 / 38479:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 119) 0 (31200 / 38479:ℚ)≤(-1462877:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1462938:ℝ)/1048576≤(slopeLo (zMid 119) 0 (31200 / 38479:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

end EHReflect.Resolution.K497