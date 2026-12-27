import EHReflect.K497K2SlopeData
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Interval
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem slope_0 : (-1:ℝ)/1048576≤normalizedSlope (zMid 0:ℝ) ∧
    normalizedSlope (zMid 0:ℝ)≤(0:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 0)) (k:=398) (r:=(398 / 399:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1:ℚ)/1048576≤slopeLo (zMid 0) 398 (398 / 399:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 0) 398 (398 / 399:ℚ)≤(0:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1:ℝ)/1048576≤(slopeLo (zMid 0) 398 (398 / 399:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_1 : (-1:ℝ)/1048576≤normalizedSlope (zMid 1:ℝ) ∧
    normalizedSlope (zMid 1:ℝ)≤(0:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 1)) (k:=132) (r:=(388 / 1191:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1:ℚ)/1048576≤slopeLo (zMid 1) 132 (388 / 1191:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 1) 132 (388 / 1191:ℚ)≤(0:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1:ℝ)/1048576≤(slopeLo (zMid 1) 132 (388 / 1191:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_2 : (-1:ℝ)/1048576≤normalizedSlope (zMid 2:ℝ) ∧
    normalizedSlope (zMid 2:ℝ)≤(0:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 2)) (k:=78) (r:=(78 / 79:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1:ℚ)/1048576≤slopeLo (zMid 2) 78 (78 / 79:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 2) 78 (78 / 79:ℚ)≤(0:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1:ℝ)/1048576≤(slopeLo (zMid 2) 78 (78 / 79:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_3 : (-1:ℝ)/1048576≤normalizedSlope (zMid 3:ℝ) ∧
    normalizedSlope (zMid 3:ℝ)≤(0:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 3)) (k:=56) (r:=(344 / 2751:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1:ℚ)/1048576≤slopeLo (zMid 3) 56 (344 / 2751:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 3) 56 (344 / 2751:ℚ)≤(0:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1:ℝ)/1048576≤(slopeLo (zMid 3) 56 (344 / 2751:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_4 : (-1:ℝ)/1048576≤normalizedSlope (zMid 4:ℝ) ∧
    normalizedSlope (zMid 4:ℝ)≤(0:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 4)) (k:=43) (r:=(1483 / 3519:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1:ℚ)/1048576≤slopeLo (zMid 4) 43 (1483 / 3519:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 4) 43 (1483 / 3519:ℚ)≤(0:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1:ℝ)/1048576≤(slopeLo (zMid 4) 43 (1483 / 3519:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_5 : (-1:ℝ)/1048576≤normalizedSlope (zMid 5:ℝ) ∧
    normalizedSlope (zMid 5:ℝ)≤(0:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 5)) (k:=35) (r:=(1435 / 4279:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1:ℚ)/1048576≤slopeLo (zMid 5) 35 (1435 / 4279:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 5) 35 (1435 / 4279:ℚ)≤(0:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1:ℝ)/1048576≤(slopeLo (zMid 5) 35 (1435 / 4279:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_6 : (-1:ℝ)/1048576≤normalizedSlope (zMid 6:ℝ) ∧
    normalizedSlope (zMid 6:ℝ)≤(0:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 6)) (k:=29) (r:=(3701 / 5031:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1:ℚ)/1048576≤slopeLo (zMid 6) 29 (3701 / 5031:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 6) 29 (3701 / 5031:ℚ)≤(0:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1:ℝ)/1048576≤(slopeLo (zMid 6) 29 (3701 / 5031:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_7 : (-1:ℝ)/1048576≤normalizedSlope (zMid 7:ℝ) ∧
    normalizedSlope (zMid 7:ℝ)≤(0:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 7)) (k:=25) (r:=(145 / 231:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1:ℚ)/1048576≤slopeLo (zMid 7) 25 (145 / 231:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 7) 25 (145 / 231:ℚ)≤(0:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1:ℝ)/1048576≤(slopeLo (zMid 7) 25 (145 / 231:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_8 : (-1:ℝ)/1048576≤normalizedSlope (zMid 8:ℝ) ∧
    normalizedSlope (zMid 8:ℝ)≤(0:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 8)) (k:=22) (r:=(3158 / 6511:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1:ℚ)/1048576≤slopeLo (zMid 8) 22 (3158 / 6511:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 8) 22 (3158 / 6511:ℚ)≤(0:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1:ℝ)/1048576≤(slopeLo (zMid 8) 22 (3158 / 6511:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_9 : (-1:ℝ)/1048576≤normalizedSlope (zMid 9:ℝ) ∧
    normalizedSlope (zMid 9:ℝ)≤(0:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 9)) (k:=20) (r:=(20 / 7239:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1:ℚ)/1048576≤slopeLo (zMid 9) 20 (20 / 7239:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 9) 20 (20 / 7239:ℚ)≤(0:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1:ℝ)/1048576≤(slopeLo (zMid 9) 20 (20 / 7239:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_10 : (-2:ℝ)/1048576≤normalizedSlope (zMid 10:ℝ) ∧
    normalizedSlope (zMid 10:ℝ)≤(-1:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 10)) (k:=17) (r:=(7897 / 7959:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-2:ℚ)/1048576≤slopeLo (zMid 10) 17 (7897 / 7959:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 10) 17 (7897 / 7959:ℚ)≤(-1:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-2:ℝ)/1048576≤(slopeLo (zMid 10) 17 (7897 / 7959:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_11 : (-8:ℝ)/1048576≤normalizedSlope (zMid 11:ℝ) ∧
    normalizedSlope (zMid 11:ℝ)≤(-7:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 11)) (k:=16) (r:=(2864 / 8671:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-8:ℚ)/1048576≤slopeLo (zMid 11) 16 (2864 / 8671:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 11) 16 (2864 / 8671:ℚ)≤(-7:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-8:ℝ)/1048576≤(slopeLo (zMid 11) 16 (2864 / 8671:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_12 : (-25:ℝ)/1048576≤normalizedSlope (zMid 12:ℝ) ∧
    normalizedSlope (zMid 12:ℝ)≤(-24:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 12)) (k:=14) (r:=(14 / 15:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-25:ℚ)/1048576≤slopeLo (zMid 12) 14 (14 / 15:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 12) 14 (14 / 15:ℚ)≤(-24:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-25:ℝ)/1048576≤(slopeLo (zMid 12) 14 (14 / 15:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_13 : (-72:ℝ)/1048576≤normalizedSlope (zMid 13:ℝ) ∧
    normalizedSlope (zMid 13:ℝ)≤(-71:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 13)) (k:=13) (r:=(7477 / 10071:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-72:ℚ)/1048576≤slopeLo (zMid 13) 13 (7477 / 10071:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 13) 13 (7477 / 10071:ℚ)≤(-71:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-72:ℝ)/1048576≤(slopeLo (zMid 13) 13 (7477 / 10071:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_14 : (-175:ℝ)/1048576≤normalizedSlope (zMid 14:ℝ) ∧
    normalizedSlope (zMid 14:ℝ)≤(-174:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 14)) (k:=12) (r:=(7692 / 10759:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-175:ℚ)/1048576≤slopeLo (zMid 14) 12 (7692 / 10759:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 14) 12 (7692 / 10759:ℚ)≤(-174:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-175:ℝ)/1048576≤(slopeLo (zMid 14) 12 (7692 / 10759:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_15 : (-378:ℝ)/1048576≤normalizedSlope (zMid 15:ℝ) ∧
    normalizedSlope (zMid 15:ℝ)≤(-377:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 15)) (k:=11) (r:=(9371 / 11439:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-378:ℚ)/1048576≤slopeLo (zMid 15) 11 (9371 / 11439:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 15) 11 (9371 / 11439:ℚ)≤(-377:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-378:ℝ)/1048576≤(slopeLo (zMid 15) 11 (9371 / 11439:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_16 : (-741:ℝ)/1048576≤normalizedSlope (zMid 16:ℝ) ∧
    normalizedSlope (zMid 16:ℝ)≤(-740:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 16)) (k:=11) (r:=(379 / 12111:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-741:ℚ)/1048576≤slopeLo (zMid 16) 11 (379 / 12111:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 16) 11 (379 / 12111:ℚ)≤(-740:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-741:ℝ)/1048576≤(slopeLo (zMid 16) 11 (379 / 12111:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_17 : (-1339:ℝ)/1048576≤normalizedSlope (zMid 17:ℝ) ∧
    normalizedSlope (zMid 17:ℝ)≤(-1338:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 17)) (k:=10) (r:=(170 / 511:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1339:ℚ)/1048576≤slopeLo (zMid 17) 10 (170 / 511:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 17) 10 (170 / 511:ℚ)≤(-1338:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1339:ℝ)/1048576≤(slopeLo (zMid 17) 10 (170 / 511:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_18 : (-2260:ℝ)/1048576≤normalizedSlope (zMid 18:ℝ) ∧
    normalizedSlope (zMid 18:ℝ)≤(-2259:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 18)) (k:=9) (r:=(9521 / 13431:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-2260:ℚ)/1048576≤slopeLo (zMid 18) 9 (9521 / 13431:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 18) 9 (9521 / 13431:ℚ)≤(-2259:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-2260:ℝ)/1048576≤(slopeLo (zMid 18) 9 (9521 / 13431:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_19 : (-3602:ℝ)/1048576≤normalizedSlope (zMid 19:ℝ) ∧
    normalizedSlope (zMid 19:ℝ)≤(-3601:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 19)) (k:=9) (r:=(2089 / 14079:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-3602:ℚ)/1048576≤slopeLo (zMid 19) 9 (2089 / 14079:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 19) 9 (2089 / 14079:ℚ)≤(-3601:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-3602:ℝ)/1048576≤(slopeLo (zMid 19) 9 (2089 / 14079:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

end EHReflect.Resolution.K497