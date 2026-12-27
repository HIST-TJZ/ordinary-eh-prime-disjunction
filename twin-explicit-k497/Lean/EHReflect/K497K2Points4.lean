import EHReflect.K497K2SlopeData
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Interval
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem slope_80 : (-1065864:ℝ)/1048576≤normalizedSlope (zMid 80:ℝ) ∧
    normalizedSlope (zMid 80:ℝ)≤(-1065812:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 80)) (k:=0) (r:=(31200 / 38479:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1065864:ℚ)/1048576≤slopeLo (zMid 80) 0 (31200 / 38479:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 80) 0 (31200 / 38479:ℚ)≤(-1065812:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1065864:ℝ)/1048576≤(slopeLo (zMid 80) 0 (31200 / 38479:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_81 : (-1080617:ℝ)/1048576≤normalizedSlope (zMid 81:ℝ) ∧
    normalizedSlope (zMid 81:ℝ)≤(-1080564:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 81)) (k:=0) (r:=(29600 / 38631:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1080617:ℚ)/1048576≤slopeLo (zMid 81) 0 (29600 / 38631:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 81) 0 (29600 / 38631:ℚ)≤(-1080564:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1080617:ℝ)/1048576≤(slopeLo (zMid 81) 0 (29600 / 38631:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_82 : (-1095093:ℝ)/1048576≤normalizedSlope (zMid 82:ℝ) ∧
    normalizedSlope (zMid 82:ℝ)≤(-1095039:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 82)) (k:=0) (r:=(1120 / 1551:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1095093:ℚ)/1048576≤slopeLo (zMid 82) 0 (1120 / 1551:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 82) 0 (1120 / 1551:ℚ)≤(-1095039:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1095093:ℝ)/1048576≤(slopeLo (zMid 82) 0 (1120 / 1551:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_83 : (-1109300:ℝ)/1048576≤normalizedSlope (zMid 83:ℝ) ∧
    normalizedSlope (zMid 83:ℝ)≤(-1109246:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 83)) (k:=0) (r:=(26400 / 38911:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1109300:ℚ)/1048576≤slopeLo (zMid 83) 0 (26400 / 38911:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 83) 0 (26400 / 38911:ℚ)≤(-1109246:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1109300:ℝ)/1048576≤(slopeLo (zMid 83) 0 (26400 / 38911:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_84 : (-1123248:ℝ)/1048576≤normalizedSlope (zMid 84:ℝ) ∧
    normalizedSlope (zMid 84:ℝ)≤(-1123193:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 84)) (k:=0) (r:=(24800 / 39039:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1123248:ℚ)/1048576≤slopeLo (zMid 84) 0 (24800 / 39039:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 84) 0 (24800 / 39039:ℚ)≤(-1123193:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1123248:ℝ)/1048576≤(slopeLo (zMid 84) 0 (24800 / 39039:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_85 : (-1136944:ℝ)/1048576≤normalizedSlope (zMid 85:ℝ) ∧
    normalizedSlope (zMid 85:ℝ)≤(-1136889:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 85)) (k:=0) (r:=(23200 / 39159:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1136944:ℚ)/1048576≤slopeLo (zMid 85) 0 (23200 / 39159:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 85) 0 (23200 / 39159:ℚ)≤(-1136889:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1136944:ℝ)/1048576≤(slopeLo (zMid 85) 0 (23200 / 39159:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_86 : (-1150396:ℝ)/1048576≤normalizedSlope (zMid 86:ℝ) ∧
    normalizedSlope (zMid 86:ℝ)≤(-1150340:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 86)) (k:=0) (r:=(21600 / 39271:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1150396:ℚ)/1048576≤slopeLo (zMid 86) 0 (21600 / 39271:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 86) 0 (21600 / 39271:ℚ)≤(-1150340:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1150396:ℝ)/1048576≤(slopeLo (zMid 86) 0 (21600 / 39271:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_87 : (-1163610:ℝ)/1048576≤normalizedSlope (zMid 87:ℝ) ∧
    normalizedSlope (zMid 87:ℝ)≤(-1163555:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 87)) (k:=0) (r:=(32 / 63:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1163610:ℚ)/1048576≤slopeLo (zMid 87) 0 (32 / 63:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 87) 0 (32 / 63:ℚ)≤(-1163555:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1163610:ℝ)/1048576≤(slopeLo (zMid 87) 0 (32 / 63:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_88 : (-1176594:ℝ)/1048576≤normalizedSlope (zMid 88:ℝ) ∧
    normalizedSlope (zMid 88:ℝ)≤(-1176539:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 88)) (k:=0) (r:=(18400 / 39471:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1176594:ℚ)/1048576≤slopeLo (zMid 88) 0 (18400 / 39471:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 88) 0 (18400 / 39471:ℚ)≤(-1176539:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1176594:ℝ)/1048576≤(slopeLo (zMid 88) 0 (18400 / 39471:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_89 : (-1189353:ℝ)/1048576≤normalizedSlope (zMid 89:ℝ) ∧
    normalizedSlope (zMid 89:ℝ)≤(-1189298:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 89)) (k:=0) (r:=(16800 / 39559:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1189353:ℚ)/1048576≤slopeLo (zMid 89) 0 (16800 / 39559:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 89) 0 (16800 / 39559:ℚ)≤(-1189298:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1189353:ℝ)/1048576≤(slopeLo (zMid 89) 0 (16800 / 39559:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_90 : (-1201894:ℝ)/1048576≤normalizedSlope (zMid 90:ℝ) ∧
    normalizedSlope (zMid 90:ℝ)≤(-1201839:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 90)) (k:=0) (r:=(15200 / 39639:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1201894:ℚ)/1048576≤slopeLo (zMid 90) 0 (15200 / 39639:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 90) 0 (15200 / 39639:ℚ)≤(-1201839:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1201894:ℝ)/1048576≤(slopeLo (zMid 90) 0 (15200 / 39639:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_91 : (-1214220:ℝ)/1048576≤normalizedSlope (zMid 91:ℝ) ∧
    normalizedSlope (zMid 91:ℝ)≤(-1214167:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 91)) (k:=0) (r:=(13600 / 39711:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1214220:ℚ)/1048576≤slopeLo (zMid 91) 0 (13600 / 39711:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 91) 0 (13600 / 39711:ℚ)≤(-1214167:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1214220:ℝ)/1048576≤(slopeLo (zMid 91) 0 (13600 / 39711:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_92 : (-1226337:ℝ)/1048576≤normalizedSlope (zMid 92:ℝ) ∧
    normalizedSlope (zMid 92:ℝ)≤(-1226284:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 92)) (k:=0) (r:=(480 / 1591:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1226337:ℚ)/1048576≤slopeLo (zMid 92) 0 (480 / 1591:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 92) 0 (480 / 1591:ℚ)≤(-1226284:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1226337:ℝ)/1048576≤(slopeLo (zMid 92) 0 (480 / 1591:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_93 : (-1238247:ℝ)/1048576≤normalizedSlope (zMid 93:ℝ) ∧
    normalizedSlope (zMid 93:ℝ)≤(-1238196:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 93)) (k:=0) (r:=(10400 / 39831:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1238247:ℚ)/1048576≤slopeLo (zMid 93) 0 (10400 / 39831:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 93) 0 (10400 / 39831:ℚ)≤(-1238196:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1238247:ℝ)/1048576≤(slopeLo (zMid 93) 0 (10400 / 39831:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_94 : (-1249953:ℝ)/1048576≤normalizedSlope (zMid 94:ℝ) ∧
    normalizedSlope (zMid 94:ℝ)≤(-1249904:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 94)) (k:=0) (r:=(8800 / 39879:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1249953:ℚ)/1048576≤slopeLo (zMid 94) 0 (8800 / 39879:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 94) 0 (8800 / 39879:ℚ)≤(-1249904:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1249953:ℝ)/1048576≤(slopeLo (zMid 94) 0 (8800 / 39879:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_95 : (-1261457:ℝ)/1048576≤normalizedSlope (zMid 95:ℝ) ∧
    normalizedSlope (zMid 95:ℝ)≤(-1261409:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 95)) (k:=0) (r:=(7200 / 39919:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1261457:ℚ)/1048576≤slopeLo (zMid 95) 0 (7200 / 39919:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 95) 0 (7200 / 39919:ℚ)≤(-1261409:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1261457:ℝ)/1048576≤(slopeLo (zMid 95) 0 (7200 / 39919:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_96 : (-1272759:ℝ)/1048576≤normalizedSlope (zMid 96:ℝ) ∧
    normalizedSlope (zMid 96:ℝ)≤(-1272714:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 96)) (k:=0) (r:=(5600 / 39951:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1272759:ℚ)/1048576≤slopeLo (zMid 96) 0 (5600 / 39951:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 96) 0 (5600 / 39951:ℚ)≤(-1272714:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1272759:ℝ)/1048576≤(slopeLo (zMid 96) 0 (5600 / 39951:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_97 : (-1283860:ℝ)/1048576≤normalizedSlope (zMid 97:ℝ) ∧
    normalizedSlope (zMid 97:ℝ)≤(-1283818:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 97)) (k:=0) (r:=(160 / 1599:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1283860:ℚ)/1048576≤slopeLo (zMid 97) 0 (160 / 1599:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 97) 0 (160 / 1599:ℚ)≤(-1283818:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1283860:ℝ)/1048576≤(slopeLo (zMid 97) 0 (160 / 1599:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_98 : (-1294758:ℝ)/1048576≤normalizedSlope (zMid 98:ℝ) ∧
    normalizedSlope (zMid 98:ℝ)≤(-1294719:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 98)) (k:=0) (r:=(2400 / 39991:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1294758:ℚ)/1048576≤slopeLo (zMid 98) 0 (2400 / 39991:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 98) 0 (2400 / 39991:ℚ)≤(-1294719:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1294758:ℝ)/1048576≤(slopeLo (zMid 98) 0 (2400 / 39991:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_99 : (-1305451:ℝ)/1048576≤normalizedSlope (zMid 99:ℝ) ∧
    normalizedSlope (zMid 99:ℝ)≤(-1305416:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 99)) (k:=0) (r:=(800 / 39999:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1305451:ℚ)/1048576≤slopeLo (zMid 99) 0 (800 / 39999:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 99) 0 (800 / 39999:ℚ)≤(-1305416:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1305451:ℝ)/1048576≤(slopeLo (zMid 99) 0 (800 / 39999:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

end EHReflect.Resolution.K497