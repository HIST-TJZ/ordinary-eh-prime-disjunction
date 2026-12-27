import EHReflect.K497K2SlopeData
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Interval
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem slope_180 : (-532557:ℝ)/1048576≤normalizedSlope (zMid 180:ℝ) ∧
    normalizedSlope (zMid 180:ℝ)≤(-532554:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 180)) (k:=9) (r:=(2089 / 14079:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-532557:ℚ)/1048576≤slopeLo (zMid 180) 9 (2089 / 14079:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 180) 9 (2089 / 14079:ℚ)≤(-532554:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-532557:ℝ)/1048576≤(slopeLo (zMid 180) 9 (2089 / 14079:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_181 : (-529549:ℝ)/1048576≤normalizedSlope (zMid 181:ℝ) ∧
    normalizedSlope (zMid 181:ℝ)≤(-529548:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 181)) (k:=9) (r:=(9521 / 13431:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-529549:ℚ)/1048576≤slopeLo (zMid 181) 9 (9521 / 13431:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 181) 9 (9521 / 13431:ℚ)≤(-529548:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-529549:ℝ)/1048576≤(slopeLo (zMid 181) 9 (9521 / 13431:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_182 : (-527449:ℝ)/1048576≤normalizedSlope (zMid 182:ℝ) ∧
    normalizedSlope (zMid 182:ℝ)≤(-527447:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 182)) (k:=10) (r:=(170 / 511:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-527449:ℚ)/1048576≤slopeLo (zMid 182) 10 (170 / 511:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 182) 10 (170 / 511:ℚ)≤(-527447:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-527449:ℝ)/1048576≤(slopeLo (zMid 182) 10 (170 / 511:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_183 : (-526062:ℝ)/1048576≤normalizedSlope (zMid 183:ℝ) ∧
    normalizedSlope (zMid 183:ℝ)≤(-526060:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 183)) (k:=11) (r:=(379 / 12111:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-526062:ℚ)/1048576≤slopeLo (zMid 183) 11 (379 / 12111:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 183) 11 (379 / 12111:ℚ)≤(-526060:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-526062:ℝ)/1048576≤(slopeLo (zMid 183) 11 (379 / 12111:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_184 : (-525205:ℝ)/1048576≤normalizedSlope (zMid 184:ℝ) ∧
    normalizedSlope (zMid 184:ℝ)≤(-525204:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 184)) (k:=11) (r:=(9371 / 11439:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-525205:ℚ)/1048576≤slopeLo (zMid 184) 11 (9371 / 11439:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 184) 11 (9371 / 11439:ℚ)≤(-525204:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-525205:ℝ)/1048576≤(slopeLo (zMid 184) 11 (9371 / 11439:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_185 : (-524718:ℝ)/1048576≤normalizedSlope (zMid 185:ℝ) ∧
    normalizedSlope (zMid 185:ℝ)≤(-524716:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 185)) (k:=12) (r:=(7692 / 10759:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524718:ℚ)/1048576≤slopeLo (zMid 185) 12 (7692 / 10759:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 185) 12 (7692 / 10759:ℚ)≤(-524716:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524718:ℝ)/1048576≤(slopeLo (zMid 185) 12 (7692 / 10759:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_186 : (-524466:ℝ)/1048576≤normalizedSlope (zMid 186:ℝ) ∧
    normalizedSlope (zMid 186:ℝ)≤(-524465:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 186)) (k:=13) (r:=(7477 / 10071:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524466:ℚ)/1048576≤slopeLo (zMid 186) 13 (7477 / 10071:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 186) 13 (7477 / 10071:ℚ)≤(-524465:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524466:ℝ)/1048576≤(slopeLo (zMid 186) 13 (7477 / 10071:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_187 : (-524352:ℝ)/1048576≤normalizedSlope (zMid 187:ℝ) ∧
    normalizedSlope (zMid 187:ℝ)≤(-524351:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 187)) (k:=14) (r:=(14 / 15:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524352:ℚ)/1048576≤slopeLo (zMid 187) 14 (14 / 15:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 187) 14 (14 / 15:ℚ)≤(-524351:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524352:ℝ)/1048576≤(slopeLo (zMid 187) 14 (14 / 15:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_188 : (-524307:ℝ)/1048576≤normalizedSlope (zMid 188:ℝ) ∧
    normalizedSlope (zMid 188:ℝ)≤(-524306:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 188)) (k:=16) (r:=(2864 / 8671:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524307:ℚ)/1048576≤slopeLo (zMid 188) 16 (2864 / 8671:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 188) 16 (2864 / 8671:ℚ)≤(-524306:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524307:ℝ)/1048576≤(slopeLo (zMid 188) 16 (2864 / 8671:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_189 : (-524293:ℝ)/1048576≤normalizedSlope (zMid 189:ℝ) ∧
    normalizedSlope (zMid 189:ℝ)≤(-524292:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 189)) (k:=17) (r:=(7897 / 7959:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524293:ℚ)/1048576≤slopeLo (zMid 189) 17 (7897 / 7959:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 189) 17 (7897 / 7959:ℚ)≤(-524292:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524293:ℝ)/1048576≤(slopeLo (zMid 189) 17 (7897 / 7959:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_190 : (-524289:ℝ)/1048576≤normalizedSlope (zMid 190:ℝ) ∧
    normalizedSlope (zMid 190:ℝ)≤(-524288:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 190)) (k:=20) (r:=(20 / 7239:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524289:ℚ)/1048576≤slopeLo (zMid 190) 20 (20 / 7239:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 190) 20 (20 / 7239:ℚ)≤(-524288:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524289:ℝ)/1048576≤(slopeLo (zMid 190) 20 (20 / 7239:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_191 : (-524289:ℝ)/1048576≤normalizedSlope (zMid 191:ℝ) ∧
    normalizedSlope (zMid 191:ℝ)≤(-524288:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 191)) (k:=22) (r:=(3158 / 6511:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524289:ℚ)/1048576≤slopeLo (zMid 191) 22 (3158 / 6511:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 191) 22 (3158 / 6511:ℚ)≤(-524288:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524289:ℝ)/1048576≤(slopeLo (zMid 191) 22 (3158 / 6511:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_192 : (-524289:ℝ)/1048576≤normalizedSlope (zMid 192:ℝ) ∧
    normalizedSlope (zMid 192:ℝ)≤(-524288:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 192)) (k:=25) (r:=(145 / 231:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524289:ℚ)/1048576≤slopeLo (zMid 192) 25 (145 / 231:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 192) 25 (145 / 231:ℚ)≤(-524288:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524289:ℝ)/1048576≤(slopeLo (zMid 192) 25 (145 / 231:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_193 : (-524289:ℝ)/1048576≤normalizedSlope (zMid 193:ℝ) ∧
    normalizedSlope (zMid 193:ℝ)≤(-524288:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 193)) (k:=29) (r:=(3701 / 5031:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524289:ℚ)/1048576≤slopeLo (zMid 193) 29 (3701 / 5031:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 193) 29 (3701 / 5031:ℚ)≤(-524288:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524289:ℝ)/1048576≤(slopeLo (zMid 193) 29 (3701 / 5031:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_194 : (-524289:ℝ)/1048576≤normalizedSlope (zMid 194:ℝ) ∧
    normalizedSlope (zMid 194:ℝ)≤(-524288:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 194)) (k:=35) (r:=(1435 / 4279:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524289:ℚ)/1048576≤slopeLo (zMid 194) 35 (1435 / 4279:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 194) 35 (1435 / 4279:ℚ)≤(-524288:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524289:ℝ)/1048576≤(slopeLo (zMid 194) 35 (1435 / 4279:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_195 : (-524289:ℝ)/1048576≤normalizedSlope (zMid 195:ℝ) ∧
    normalizedSlope (zMid 195:ℝ)≤(-524288:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 195)) (k:=43) (r:=(1483 / 3519:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524289:ℚ)/1048576≤slopeLo (zMid 195) 43 (1483 / 3519:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 195) 43 (1483 / 3519:ℚ)≤(-524288:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524289:ℝ)/1048576≤(slopeLo (zMid 195) 43 (1483 / 3519:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_196 : (-524289:ℝ)/1048576≤normalizedSlope (zMid 196:ℝ) ∧
    normalizedSlope (zMid 196:ℝ)≤(-524288:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 196)) (k:=56) (r:=(344 / 2751:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524289:ℚ)/1048576≤slopeLo (zMid 196) 56 (344 / 2751:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 196) 56 (344 / 2751:ℚ)≤(-524288:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524289:ℝ)/1048576≤(slopeLo (zMid 196) 56 (344 / 2751:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_197 : (-524289:ℝ)/1048576≤normalizedSlope (zMid 197:ℝ) ∧
    normalizedSlope (zMid 197:ℝ)≤(-524288:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 197)) (k:=78) (r:=(78 / 79:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524289:ℚ)/1048576≤slopeLo (zMid 197) 78 (78 / 79:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 197) 78 (78 / 79:ℚ)≤(-524288:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524289:ℝ)/1048576≤(slopeLo (zMid 197) 78 (78 / 79:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_198 : (-524289:ℝ)/1048576≤normalizedSlope (zMid 198:ℝ) ∧
    normalizedSlope (zMid 198:ℝ)≤(-524288:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 198)) (k:=132) (r:=(388 / 1191:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524289:ℚ)/1048576≤slopeLo (zMid 198) 132 (388 / 1191:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 198) 132 (388 / 1191:ℚ)≤(-524288:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524289:ℝ)/1048576≤(slopeLo (zMid 198) 132 (388 / 1191:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_199 : (-524289:ℝ)/1048576≤normalizedSlope (zMid 199:ℝ) ∧
    normalizedSlope (zMid 199:ℝ)≤(-524288:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 199)) (k:=398) (r:=(398 / 399:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-524289:ℚ)/1048576≤slopeLo (zMid 199) 398 (398 / 399:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 199) 398 (398 / 399:ℚ)≤(-524288:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-524289:ℝ)/1048576≤(slopeLo (zMid 199) 398 (398 / 399:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

end EHReflect.Resolution.K497