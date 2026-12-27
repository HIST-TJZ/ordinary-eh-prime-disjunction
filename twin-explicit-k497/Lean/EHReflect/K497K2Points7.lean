import EHReflect.K497K2SlopeData
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Interval
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem slope_140 : (-1382728:ℝ)/1048576≤normalizedSlope (zMid 140:ℝ) ∧
    normalizedSlope (zMid 140:ℝ)≤(-1382654:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 140)) (k:=1) (r:=(31361 / 33439:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1382728:ℚ)/1048576≤slopeLo (zMid 140) 1 (31361 / 33439:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 140) 1 (31361 / 33439:ℚ)≤(-1382654:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1382728:ℝ)/1048576≤(slopeLo (zMid 140) 1 (31361 / 33439:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_141 : (-1368077:ℝ)/1048576≤normalizedSlope (zMid 141:ℝ) ∧
    normalizedSlope (zMid 141:ℝ)≤(-1367891:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 141)) (k:=2) (r:=(178 / 33111:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1368077:ℚ)/1048576≤slopeLo (zMid 141) 2 (178 / 33111:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 141) 2 (178 / 33111:ℚ)≤(-1367891:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1368077:ℝ)/1048576≤(slopeLo (zMid 141) 2 (178 / 33111:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_142 : (-1352298:ℝ)/1048576≤normalizedSlope (zMid 142:ℝ) ∧
    normalizedSlope (zMid 142:ℝ)≤(-1352125:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 142)) (k:=2) (r:=(98 / 1311:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1352298:ℚ)/1048576≤slopeLo (zMid 142) 2 (98 / 1311:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 142) 2 (98 / 1311:ℚ)≤(-1352125:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1352298:ℝ)/1048576≤(slopeLo (zMid 142) 2 (98 / 1311:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_143 : (-1335363:ℝ)/1048576≤normalizedSlope (zMid 143:ℝ) ∧
    normalizedSlope (zMid 143:ℝ)≤(-1335204:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 143)) (k:=2) (r:=(4738 / 32431:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1335363:ℚ)/1048576≤slopeLo (zMid 143) 2 (4738 / 32431:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 143) 2 (4738 / 32431:ℚ)≤(-1335204:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1335363:ℝ)/1048576≤(slopeLo (zMid 143) 2 (4738 / 32431:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_144 : (-1317276:ℝ)/1048576≤normalizedSlope (zMid 144:ℝ) ∧
    normalizedSlope (zMid 144:ℝ)≤(-1317129:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 144)) (k:=2) (r:=(7042 / 32079:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1317276:ℚ)/1048576≤slopeLo (zMid 144) 2 (7042 / 32079:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 144) 2 (7042 / 32079:ℚ)≤(-1317129:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1317276:ℝ)/1048576≤(slopeLo (zMid 144) 2 (7042 / 32079:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_145 : (-1298046:ℝ)/1048576≤normalizedSlope (zMid 145:ℝ) ∧
    normalizedSlope (zMid 145:ℝ)≤(-1297912:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 145)) (k:=2) (r:=(9362 / 31719:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1298046:ℚ)/1048576≤slopeLo (zMid 145) 2 (9362 / 31719:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 145) 2 (9362 / 31719:ℚ)≤(-1297912:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1298046:ℝ)/1048576≤(slopeLo (zMid 145) 2 (9362 / 31719:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_146 : (-1277690:ℝ)/1048576≤normalizedSlope (zMid 146:ℝ) ∧
    normalizedSlope (zMid 146:ℝ)≤(-1277568:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 146)) (k:=2) (r:=(11698 / 31351:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1277690:ℚ)/1048576≤slopeLo (zMid 146) 2 (11698 / 31351:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 146) 2 (11698 / 31351:ℚ)≤(-1277568:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1277690:ℝ)/1048576≤(slopeLo (zMid 146) 2 (11698 / 31351:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_147 : (-1256233:ℝ)/1048576≤normalizedSlope (zMid 147:ℝ) ∧
    normalizedSlope (zMid 147:ℝ)≤(-1256122:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 147)) (k:=2) (r:=(562 / 1239:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1256233:ℚ)/1048576≤slopeLo (zMid 147) 2 (562 / 1239:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 147) 2 (562 / 1239:ℚ)≤(-1256122:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1256233:ℝ)/1048576≤(slopeLo (zMid 147) 2 (562 / 1239:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_148 : (-1233706:ℝ)/1048576≤normalizedSlope (zMid 148:ℝ) ∧
    normalizedSlope (zMid 148:ℝ)≤(-1233606:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 148)) (k:=2) (r:=(16418 / 30591:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1233706:ℚ)/1048576≤slopeLo (zMid 148) 2 (16418 / 30591:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 148) 2 (16418 / 30591:ℚ)≤(-1233606:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1233706:ℝ)/1048576≤(slopeLo (zMid 148) 2 (16418 / 30591:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_149 : (-1210150:ℝ)/1048576≤normalizedSlope (zMid 149:ℝ) ∧
    normalizedSlope (zMid 149:ℝ)≤(-1210061:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 149)) (k:=2) (r:=(18802 / 30199:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1210150:ℚ)/1048576≤slopeLo (zMid 149) 2 (18802 / 30199:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 149) 2 (18802 / 30199:ℚ)≤(-1210061:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1210150:ℝ)/1048576≤(slopeLo (zMid 149) 2 (18802 / 30199:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_150 : (-1185615:ℝ)/1048576≤normalizedSlope (zMid 150:ℝ) ∧
    normalizedSlope (zMid 150:ℝ)≤(-1185536:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 150)) (k:=2) (r:=(21202 / 29799:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1185615:ℚ)/1048576≤slopeLo (zMid 150) 2 (21202 / 29799:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 150) 2 (21202 / 29799:ℚ)≤(-1185536:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1185615:ℝ)/1048576≤(slopeLo (zMid 150) 2 (21202 / 29799:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_151 : (-1160161:ℝ)/1048576≤normalizedSlope (zMid 151:ℝ) ∧
    normalizedSlope (zMid 151:ℝ)≤(-1160091:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 151)) (k:=2) (r:=(23618 / 29391:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1160161:ℚ)/1048576≤slopeLo (zMid 151) 2 (23618 / 29391:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 151) 2 (23618 / 29391:ℚ)≤(-1160091:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1160161:ℝ)/1048576≤(slopeLo (zMid 151) 2 (23618 / 29391:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_152 : (-1133857:ℝ)/1048576≤normalizedSlope (zMid 152:ℝ) ∧
    normalizedSlope (zMid 152:ℝ)≤(-1133796:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 152)) (k:=2) (r:=(1042 / 1159:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1133857:ℚ)/1048576≤slopeLo (zMid 152) 2 (1042 / 1159:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 152) 2 (1042 / 1159:ℚ)≤(-1133796:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1133857:ℝ)/1048576≤(slopeLo (zMid 152) 2 (1042 / 1159:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_153 : (-1106785:ℝ)/1048576≤normalizedSlope (zMid 153:ℝ) ∧
    normalizedSlope (zMid 153:ℝ)≤(-1106731:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 153)) (k:=2) (r:=(28498 / 28551:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1106785:ℚ)/1048576≤slopeLo (zMid 153) 2 (28498 / 28551:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 153) 2 (28498 / 28551:ℚ)≤(-1106731:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1106785:ℝ)/1048576≤(slopeLo (zMid 153) 2 (28498 / 28551:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_154 : (-1078963:ℝ)/1048576≤normalizedSlope (zMid 154:ℝ) ∧
    normalizedSlope (zMid 154:ℝ)≤(-1078838:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 154)) (k:=3) (r:=(2843 / 28119:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1078963:ℚ)/1048576≤slopeLo (zMid 154) 3 (2843 / 28119:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 154) 3 (2843 / 28119:ℚ)≤(-1078838:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1078963:ℝ)/1048576≤(slopeLo (zMid 154) 3 (2843 / 28119:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_155 : (-1050588:ℝ)/1048576≤normalizedSlope (zMid 155:ℝ) ∧
    normalizedSlope (zMid 155:ℝ)≤(-1050481:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 155)) (k:=3) (r:=(5763 / 27679:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1050588:ℚ)/1048576≤slopeLo (zMid 155) 3 (5763 / 27679:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 155) 3 (5763 / 27679:ℚ)≤(-1050481:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1050588:ℝ)/1048576≤(slopeLo (zMid 155) 3 (5763 / 27679:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_156 : (-1021729:ℝ)/1048576≤normalizedSlope (zMid 156:ℝ) ∧
    normalizedSlope (zMid 156:ℝ)≤(-1021637:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 156)) (k:=3) (r:=(8707 / 27231:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1021729:ℚ)/1048576≤slopeLo (zMid 156) 3 (8707 / 27231:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 156) 3 (8707 / 27231:ℚ)≤(-1021637:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1021729:ℝ)/1048576≤(slopeLo (zMid 156) 3 (8707 / 27231:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_157 : (-992502:ℝ)/1048576≤normalizedSlope (zMid 157:ℝ) ∧
    normalizedSlope (zMid 157:ℝ)≤(-992425:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 157)) (k:=3) (r:=(467 / 1071:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-992502:ℚ)/1048576≤slopeLo (zMid 157) 3 (467 / 1071:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 157) 3 (467 / 1071:ℚ)≤(-992425:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-992502:ℝ)/1048576≤(slopeLo (zMid 157) 3 (467 / 1071:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_158 : (-963034:ℝ)/1048576≤normalizedSlope (zMid 158:ℝ) ∧
    normalizedSlope (zMid 158:ℝ)≤(-962969:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 158)) (k:=3) (r:=(14667 / 26311:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-963034:ℚ)/1048576≤slopeLo (zMid 158) 3 (14667 / 26311:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 158) 3 (14667 / 26311:ℚ)≤(-962969:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-963034:ℝ)/1048576≤(slopeLo (zMid 158) 3 (14667 / 26311:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_159 : (-933461:ℝ)/1048576≤normalizedSlope (zMid 159:ℝ) ∧
    normalizedSlope (zMid 159:ℝ)≤(-933407:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 159)) (k:=3) (r:=(17683 / 25839:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-933461:ℚ)/1048576≤slopeLo (zMid 159) 3 (17683 / 25839:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 159) 3 (17683 / 25839:ℚ)≤(-933407:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-933461:ℝ)/1048576≤(slopeLo (zMid 159) 3 (17683 / 25839:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

end EHReflect.Resolution.K497