import EHReflect.K497K2SlopeData
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Interval
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem slope_120 : (-1466766:ℝ)/1048576≤normalizedSlope (zMid 120:ℝ) ∧
    normalizedSlope (zMid 120:ℝ)≤(-1466706:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 120)) (k:=0) (r:=(32800 / 38319:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1466766:ℚ)/1048576≤slopeLo (zMid 120) 0 (32800 / 38319:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 120) 0 (32800 / 38319:ℚ)≤(-1466706:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1466766:ℝ)/1048576≤(slopeLo (zMid 120) 0 (32800 / 38319:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_121 : (-1470038:ℝ)/1048576≤normalizedSlope (zMid 121:ℝ) ∧
    normalizedSlope (zMid 121:ℝ)≤(-1469979:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 121)) (k:=0) (r:=(34400 / 38151:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1470038:ℚ)/1048576≤slopeLo (zMid 121) 0 (34400 / 38151:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 121) 0 (34400 / 38151:ℚ)≤(-1469979:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1470038:ℝ)/1048576≤(slopeLo (zMid 121) 0 (34400 / 38151:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_122 : (-1472724:ℝ)/1048576≤normalizedSlope (zMid 122:ℝ) ∧
    normalizedSlope (zMid 122:ℝ)≤(-1472666:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 122)) (k:=0) (r:=(1440 / 1519:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1472724:ℚ)/1048576≤slopeLo (zMid 122) 0 (1440 / 1519:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 122) 0 (1440 / 1519:ℚ)≤(-1472666:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1472724:ℝ)/1048576≤(slopeLo (zMid 122) 0 (1440 / 1519:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_123 : (-1474794:ℝ)/1048576≤normalizedSlope (zMid 123:ℝ) ∧
    normalizedSlope (zMid 123:ℝ)≤(-1474737:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 123)) (k:=0) (r:=(37600 / 37791:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1474794:ℚ)/1048576≤slopeLo (zMid 123) 0 (37600 / 37791:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 123) 0 (37600 / 37791:ℚ)≤(-1474737:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1474794:ℝ)/1048576≤(slopeLo (zMid 123) 0 (37600 / 37791:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_124 : (-1476185:ℝ)/1048576≤normalizedSlope (zMid 124:ℝ) ∧
    normalizedSlope (zMid 124:ℝ)≤(-1476035:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 124)) (k:=1) (r:=(1601 / 37599:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1476185:ℚ)/1048576≤slopeLo (zMid 124) 1 (1601 / 37599:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 124) 1 (1601 / 37599:ℚ)≤(-1476035:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1476185:ℝ)/1048576≤(slopeLo (zMid 124) 1 (1601 / 37599:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_125 : (-1476907:ℝ)/1048576≤normalizedSlope (zMid 125:ℝ) ∧
    normalizedSlope (zMid 125:ℝ)≤(-1476761:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 125)) (k:=1) (r:=(3401 / 37399:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1476907:ℚ)/1048576≤slopeLo (zMid 125) 1 (3401 / 37399:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 125) 1 (3401 / 37399:ℚ)≤(-1476761:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1476907:ℝ)/1048576≤(slopeLo (zMid 125) 1 (3401 / 37399:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_126 : (-1476911:ℝ)/1048576≤normalizedSlope (zMid 126:ℝ) ∧
    normalizedSlope (zMid 126:ℝ)≤(-1476768:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 126)) (k:=1) (r:=(5209 / 37191:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1476911:ℚ)/1048576≤slopeLo (zMid 126) 1 (5209 / 37191:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 126) 1 (5209 / 37191:ℚ)≤(-1476768:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1476911:ℝ)/1048576≤(slopeLo (zMid 126) 1 (5209 / 37191:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_127 : (-1476161:ℝ)/1048576≤normalizedSlope (zMid 127:ℝ) ∧
    normalizedSlope (zMid 127:ℝ)≤(-1476022:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 127)) (k:=1) (r:=(281 / 1479:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1476161:ℚ)/1048576≤slopeLo (zMid 127) 1 (281 / 1479:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 127) 1 (281 / 1479:ℚ)≤(-1476022:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1476161:ℝ)/1048576≤(slopeLo (zMid 127) 1 (281 / 1479:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_128 : (-1474624:ℝ)/1048576≤normalizedSlope (zMid 128:ℝ) ∧
    normalizedSlope (zMid 128:ℝ)≤(-1474489:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 128)) (k:=1) (r:=(8849 / 36751:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1474624:ℚ)/1048576≤slopeLo (zMid 128) 1 (8849 / 36751:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 128) 1 (8849 / 36751:ℚ)≤(-1474489:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1474624:ℝ)/1048576≤(slopeLo (zMid 128) 1 (8849 / 36751:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_129 : (-1472264:ℝ)/1048576≤normalizedSlope (zMid 129:ℝ) ∧
    normalizedSlope (zMid 129:ℝ)≤(-1472133:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 129)) (k:=1) (r:=(10681 / 36519:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1472264:ℚ)/1048576≤slopeLo (zMid 129) 1 (10681 / 36519:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 129) 1 (10681 / 36519:ℚ)≤(-1472133:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1472264:ℝ)/1048576≤(slopeLo (zMid 129) 1 (10681 / 36519:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_130 : (-1469046:ℝ)/1048576≤normalizedSlope (zMid 130:ℝ) ∧
    normalizedSlope (zMid 130:ℝ)≤(-1468921:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 130)) (k:=1) (r:=(12521 / 36279:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1469046:ℚ)/1048576≤slopeLo (zMid 130) 1 (12521 / 36279:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 130) 1 (12521 / 36279:ℚ)≤(-1468921:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1469046:ℝ)/1048576≤(slopeLo (zMid 130) 1 (12521 / 36279:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_131 : (-1464937:ℝ)/1048576≤normalizedSlope (zMid 131:ℝ) ∧
    normalizedSlope (zMid 131:ℝ)≤(-1464816:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 131)) (k:=1) (r:=(14369 / 36031:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1464937:ℚ)/1048576≤slopeLo (zMid 131) 1 (14369 / 36031:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 131) 1 (14369 / 36031:ℚ)≤(-1464816:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1464937:ℝ)/1048576≤(slopeLo (zMid 131) 1 (14369 / 36031:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_132 : (-1459902:ℝ)/1048576≤normalizedSlope (zMid 132:ℝ) ∧
    normalizedSlope (zMid 132:ℝ)≤(-1459786:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 132)) (k:=1) (r:=(649 / 1431:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1459902:ℚ)/1048576≤slopeLo (zMid 132) 1 (649 / 1431:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 132) 1 (649 / 1431:ℚ)≤(-1459786:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1459902:ℝ)/1048576≤(slopeLo (zMid 132) 1 (649 / 1431:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_133 : (-1453909:ℝ)/1048576≤normalizedSlope (zMid 133:ℝ) ∧
    normalizedSlope (zMid 133:ℝ)≤(-1453798:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 133)) (k:=1) (r:=(18089 / 35511:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1453909:ℚ)/1048576≤slopeLo (zMid 133) 1 (18089 / 35511:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 133) 1 (18089 / 35511:ℚ)≤(-1453798:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1453909:ℝ)/1048576≤(slopeLo (zMid 133) 1 (18089 / 35511:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_134 : (-1446926:ℝ)/1048576≤normalizedSlope (zMid 134:ℝ) ∧
    normalizedSlope (zMid 134:ℝ)≤(-1446820:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 134)) (k:=1) (r:=(19961 / 35239:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1446926:ℚ)/1048576≤slopeLo (zMid 134) 1 (19961 / 35239:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 134) 1 (19961 / 35239:ℚ)≤(-1446820:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1446926:ℝ)/1048576≤(slopeLo (zMid 134) 1 (19961 / 35239:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_135 : (-1438923:ℝ)/1048576≤normalizedSlope (zMid 135:ℝ) ∧
    normalizedSlope (zMid 135:ℝ)≤(-1438822:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 135)) (k:=1) (r:=(21841 / 34959:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1438923:ℚ)/1048576≤slopeLo (zMid 135) 1 (21841 / 34959:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 135) 1 (21841 / 34959:ℚ)≤(-1438822:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1438923:ℝ)/1048576≤(slopeLo (zMid 135) 1 (21841 / 34959:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_136 : (-1429872:ℝ)/1048576≤normalizedSlope (zMid 136:ℝ) ∧
    normalizedSlope (zMid 136:ℝ)≤(-1429777:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 136)) (k:=1) (r:=(23729 / 34671:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1429872:ℚ)/1048576≤slopeLo (zMid 136) 1 (23729 / 34671:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 136) 1 (23729 / 34671:ℚ)≤(-1429777:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1429872:ℝ)/1048576≤(slopeLo (zMid 136) 1 (23729 / 34671:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_137 : (-1419748:ℝ)/1048576≤normalizedSlope (zMid 137:ℝ) ∧
    normalizedSlope (zMid 137:ℝ)≤(-1419658:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 137)) (k:=1) (r:=(41 / 55:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1419748:ℚ)/1048576≤slopeLo (zMid 137) 1 (41 / 55:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 137) 1 (41 / 55:ℚ)≤(-1419658:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1419748:ℝ)/1048576≤(slopeLo (zMid 137) 1 (41 / 55:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_138 : (-1408528:ℝ)/1048576≤normalizedSlope (zMid 138:ℝ) ∧
    normalizedSlope (zMid 138:ℝ)≤(-1408443:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 138)) (k:=1) (r:=(27529 / 34071:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1408528:ℚ)/1048576≤slopeLo (zMid 138) 1 (27529 / 34071:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 138) 1 (27529 / 34071:ℚ)≤(-1408443:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1408528:ℝ)/1048576≤(slopeLo (zMid 138) 1 (27529 / 34071:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_139 : (-1396193:ℝ)/1048576≤normalizedSlope (zMid 139:ℝ) ∧
    normalizedSlope (zMid 139:ℝ)≤(-1396113:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 139)) (k:=1) (r:=(29441 / 33759:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1396193:ℚ)/1048576≤slopeLo (zMid 139) 1 (29441 / 33759:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 139) 1 (29441 / 33759:ℚ)≤(-1396113:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1396193:ℝ)/1048576≤(slopeLo (zMid 139) 1 (29441 / 33759:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

end EHReflect.Resolution.K497