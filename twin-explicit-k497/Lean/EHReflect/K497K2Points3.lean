import EHReflect.K497K2SlopeData
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Interval
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem slope_60 : (-701025:ℝ)/1048576≤normalizedSlope (zMid 60:ℝ) ∧
    normalizedSlope (zMid 60:ℝ)≤(-700970:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 60)) (k:=1) (r:=(29441 / 33759:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-701025:ℚ)/1048576≤slopeLo (zMid 60) 1 (29441 / 33759:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 60) 1 (29441 / 33759:ℚ)≤(-700970:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-701025:ℝ)/1048576≤(slopeLo (zMid 60) 1 (29441 / 33759:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_61 : (-722638:ℝ)/1048576≤normalizedSlope (zMid 61:ℝ) ∧
    normalizedSlope (zMid 61:ℝ)≤(-722578:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 61)) (k:=1) (r:=(27529 / 34071:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-722638:ℚ)/1048576≤slopeLo (zMid 61) 1 (27529 / 34071:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 61) 1 (27529 / 34071:ℚ)≤(-722578:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-722638:ℝ)/1048576≤(slopeLo (zMid 61) 1 (27529 / 34071:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_62 : (-743914:ℝ)/1048576≤normalizedSlope (zMid 62:ℝ) ∧
    normalizedSlope (zMid 62:ℝ)≤(-743849:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 62)) (k:=1) (r:=(41 / 55:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-743914:ℚ)/1048576≤slopeLo (zMid 62) 1 (41 / 55:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 62) 1 (41 / 55:ℚ)≤(-743849:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-743914:ℝ)/1048576≤(slopeLo (zMid 62) 1 (41 / 55:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_63 : (-764841:ℝ)/1048576≤normalizedSlope (zMid 63:ℝ) ∧
    normalizedSlope (zMid 63:ℝ)≤(-764773:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 63)) (k:=1) (r:=(23729 / 34671:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-764841:ℚ)/1048576≤slopeLo (zMid 63) 1 (23729 / 34671:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 63) 1 (23729 / 34671:ℚ)≤(-764773:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-764841:ℝ)/1048576≤(slopeLo (zMid 63) 1 (23729 / 34671:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_64 : (-785412:ℝ)/1048576≤normalizedSlope (zMid 64:ℝ) ∧
    normalizedSlope (zMid 64:ℝ)≤(-785339:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 64)) (k:=1) (r:=(21841 / 34959:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-785412:ℚ)/1048576≤slopeLo (zMid 64) 1 (21841 / 34959:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 64) 1 (21841 / 34959:ℚ)≤(-785339:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-785412:ℝ)/1048576≤(slopeLo (zMid 64) 1 (21841 / 34959:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_65 : (-805619:ℝ)/1048576≤normalizedSlope (zMid 65:ℝ) ∧
    normalizedSlope (zMid 65:ℝ)≤(-805541:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 65)) (k:=1) (r:=(19961 / 35239:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-805619:ℚ)/1048576≤slopeLo (zMid 65) 1 (19961 / 35239:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 65) 1 (19961 / 35239:ℚ)≤(-805541:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-805619:ℝ)/1048576≤(slopeLo (zMid 65) 1 (19961 / 35239:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_66 : (-825459:ℝ)/1048576≤normalizedSlope (zMid 66:ℝ) ∧
    normalizedSlope (zMid 66:ℝ)≤(-825376:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 66)) (k:=1) (r:=(18089 / 35511:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-825459:ℚ)/1048576≤slopeLo (zMid 66) 1 (18089 / 35511:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 66) 1 (18089 / 35511:ℚ)≤(-825376:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-825459:ℝ)/1048576≤(slopeLo (zMid 66) 1 (18089 / 35511:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_67 : (-844928:ℝ)/1048576≤normalizedSlope (zMid 67:ℝ) ∧
    normalizedSlope (zMid 67:ℝ)≤(-844841:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 67)) (k:=1) (r:=(649 / 1431:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-844928:ℚ)/1048576≤slopeLo (zMid 67) 1 (649 / 1431:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 67) 1 (649 / 1431:ℚ)≤(-844841:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-844928:ℝ)/1048576≤(slopeLo (zMid 67) 1 (649 / 1431:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_68 : (-864027:ℝ)/1048576≤normalizedSlope (zMid 68:ℝ) ∧
    normalizedSlope (zMid 68:ℝ)≤(-863935:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 68)) (k:=1) (r:=(14369 / 36031:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-864027:ℚ)/1048576≤slopeLo (zMid 68) 1 (14369 / 36031:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 68) 1 (14369 / 36031:ℚ)≤(-863935:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-864027:ℝ)/1048576≤(slopeLo (zMid 68) 1 (14369 / 36031:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_69 : (-882756:ℝ)/1048576≤normalizedSlope (zMid 69:ℝ) ∧
    normalizedSlope (zMid 69:ℝ)≤(-882659:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 69)) (k:=1) (r:=(12521 / 36279:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-882756:ℚ)/1048576≤slopeLo (zMid 69) 1 (12521 / 36279:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 69) 1 (12521 / 36279:ℚ)≤(-882659:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-882756:ℝ)/1048576≤(slopeLo (zMid 69) 1 (12521 / 36279:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_70 : (-901119:ℝ)/1048576≤normalizedSlope (zMid 70:ℝ) ∧
    normalizedSlope (zMid 70:ℝ)≤(-901018:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 70)) (k:=1) (r:=(10681 / 36519:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-901119:ℚ)/1048576≤slopeLo (zMid 70) 1 (10681 / 36519:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 70) 1 (10681 / 36519:ℚ)≤(-901018:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-901119:ℝ)/1048576≤(slopeLo (zMid 70) 1 (10681 / 36519:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_71 : (-919119:ℝ)/1048576≤normalizedSlope (zMid 71:ℝ) ∧
    normalizedSlope (zMid 71:ℝ)≤(-919013:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 71)) (k:=1) (r:=(8849 / 36751:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-919119:ℚ)/1048576≤slopeLo (zMid 71) 1 (8849 / 36751:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 71) 1 (8849 / 36751:ℚ)≤(-919013:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-919119:ℝ)/1048576≤(slopeLo (zMid 71) 1 (8849 / 36751:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_72 : (-936760:ℝ)/1048576≤normalizedSlope (zMid 72:ℝ) ∧
    normalizedSlope (zMid 72:ℝ)≤(-936650:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 72)) (k:=1) (r:=(281 / 1479:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-936760:ℚ)/1048576≤slopeLo (zMid 72) 1 (281 / 1479:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 72) 1 (281 / 1479:ℚ)≤(-936650:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-936760:ℝ)/1048576≤(slopeLo (zMid 72) 1 (281 / 1479:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_73 : (-954050:ℝ)/1048576≤normalizedSlope (zMid 73:ℝ) ∧
    normalizedSlope (zMid 73:ℝ)≤(-953936:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 73)) (k:=1) (r:=(5209 / 37191:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-954050:ℚ)/1048576≤slopeLo (zMid 73) 1 (5209 / 37191:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 73) 1 (5209 / 37191:ℚ)≤(-953936:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-954050:ℝ)/1048576≤(slopeLo (zMid 73) 1 (5209 / 37191:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_74 : (-970995:ℝ)/1048576≤normalizedSlope (zMid 74:ℝ) ∧
    normalizedSlope (zMid 74:ℝ)≤(-970876:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 74)) (k:=1) (r:=(3401 / 37399:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-970995:ℚ)/1048576≤slopeLo (zMid 74) 1 (3401 / 37399:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 74) 1 (3401 / 37399:ℚ)≤(-970876:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-970995:ℝ)/1048576≤(slopeLo (zMid 74) 1 (3401 / 37399:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_75 : (-987601:ℝ)/1048576≤normalizedSlope (zMid 75:ℝ) ∧
    normalizedSlope (zMid 75:ℝ)≤(-987478:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 75)) (k:=1) (r:=(1601 / 37599:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-987601:ℚ)/1048576≤slopeLo (zMid 75) 1 (1601 / 37599:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 75) 1 (1601 / 37599:ℚ)≤(-987478:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-987601:ℝ)/1048576≤(slopeLo (zMid 75) 1 (1601 / 37599:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_76 : (-1003918:ℝ)/1048576≤normalizedSlope (zMid 76:ℝ) ∧
    normalizedSlope (zMid 76:ℝ)≤(-1003871:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 76)) (k:=0) (r:=(37600 / 37791:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1003918:ℚ)/1048576≤slopeLo (zMid 76) 0 (37600 / 37791:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 76) 0 (37600 / 37791:ℚ)≤(-1003871:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1003918:ℝ)/1048576≤(slopeLo (zMid 76) 0 (37600 / 37791:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_77 : (-1019862:ℝ)/1048576≤normalizedSlope (zMid 77:ℝ) ∧
    normalizedSlope (zMid 77:ℝ)≤(-1019813:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 77)) (k:=0) (r:=(1440 / 1519:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1019862:ℚ)/1048576≤slopeLo (zMid 77) 0 (1440 / 1519:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 77) 0 (1440 / 1519:ℚ)≤(-1019813:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1019862:ℝ)/1048576≤(slopeLo (zMid 77) 0 (1440 / 1519:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_78 : (-1035495:ℝ)/1048576≤normalizedSlope (zMid 78:ℝ) ∧
    normalizedSlope (zMid 78:ℝ)≤(-1035445:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 78)) (k:=0) (r:=(34400 / 38151:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1035495:ℚ)/1048576≤slopeLo (zMid 78) 0 (34400 / 38151:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 78) 0 (34400 / 38151:ℚ)≤(-1035445:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1035495:ℝ)/1048576≤(slopeLo (zMid 78) 0 (34400 / 38151:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_79 : (-1050827:ℝ)/1048576≤normalizedSlope (zMid 79:ℝ) ∧
    normalizedSlope (zMid 79:ℝ)≤(-1050776:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 79)) (k:=0) (r:=(32800 / 38319:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-1050827:ℚ)/1048576≤slopeLo (zMid 79) 0 (32800 / 38319:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 79) 0 (32800 / 38319:ℚ)≤(-1050776:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-1050827:ℝ)/1048576≤(slopeLo (zMid 79) 0 (32800 / 38319:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

end EHReflect.Resolution.K497