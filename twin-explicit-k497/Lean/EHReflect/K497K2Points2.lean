import EHReflect.K497K2SlopeData
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Interval
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem slope_40 : (-241334:ℝ)/1048576≤normalizedSlope (zMid 40:ℝ) ∧
    normalizedSlope (zMid 40:ℝ)≤(-241304:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 40)) (k:=3) (r:=(17683 / 25839:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-241334:ℚ)/1048576≤slopeLo (zMid 40) 3 (17683 / 25839:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 40) 3 (17683 / 25839:ℚ)≤(-241304:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-241334:ℝ)/1048576≤(slopeLo (zMid 40) 3 (17683 / 25839:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_41 : (-262653:ℝ)/1048576≤normalizedSlope (zMid 41:ℝ) ∧
    normalizedSlope (zMid 41:ℝ)≤(-262617:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 41)) (k:=3) (r:=(14667 / 26311:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-262653:ℚ)/1048576≤slopeLo (zMid 41) 3 (14667 / 26311:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 41) 3 (14667 / 26311:ℚ)≤(-262617:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-262653:ℝ)/1048576≤(slopeLo (zMid 41) 3 (14667 / 26311:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_42 : (-284508:ℝ)/1048576≤normalizedSlope (zMid 42:ℝ) ∧
    normalizedSlope (zMid 42:ℝ)≤(-284463:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 42)) (k:=3) (r:=(467 / 1071:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-284508:ℚ)/1048576≤slopeLo (zMid 42) 3 (467 / 1071:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 42) 3 (467 / 1071:ℚ)≤(-284463:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-284508:ℝ)/1048576≤(slopeLo (zMid 42) 3 (467 / 1071:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_43 : (-306828:ℝ)/1048576≤normalizedSlope (zMid 43:ℝ) ∧
    normalizedSlope (zMid 43:ℝ)≤(-306775:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 43)) (k:=3) (r:=(8707 / 27231:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-306828:ℚ)/1048576≤slopeLo (zMid 43) 3 (8707 / 27231:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 43) 3 (8707 / 27231:ℚ)≤(-306775:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-306828:ℝ)/1048576≤(slopeLo (zMid 43) 3 (8707 / 27231:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_44 : (-329546:ℝ)/1048576≤normalizedSlope (zMid 44:ℝ) ∧
    normalizedSlope (zMid 44:ℝ)≤(-329483:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 44)) (k:=3) (r:=(5763 / 27679:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-329546:ℚ)/1048576≤slopeLo (zMid 44) 3 (5763 / 27679:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 44) 3 (5763 / 27679:ℚ)≤(-329483:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-329546:ℝ)/1048576≤(slopeLo (zMid 44) 3 (5763 / 27679:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_45 : (-352594:ℝ)/1048576≤normalizedSlope (zMid 45:ℝ) ∧
    normalizedSlope (zMid 45:ℝ)≤(-352520:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 45)) (k:=3) (r:=(2843 / 28119:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-352594:ℚ)/1048576≤slopeLo (zMid 45) 3 (2843 / 28119:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 45) 3 (2843 / 28119:ℚ)≤(-352520:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-352594:ℝ)/1048576≤(slopeLo (zMid 45) 3 (2843 / 28119:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_46 : (-375936:ℝ)/1048576≤normalizedSlope (zMid 46:ℝ) ∧
    normalizedSlope (zMid 46:ℝ)≤(-375904:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 46)) (k:=2) (r:=(28498 / 28551:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-375936:ℚ)/1048576≤slopeLo (zMid 46) 2 (28498 / 28551:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 46) 2 (28498 / 28551:ℚ)≤(-375904:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-375936:ℝ)/1048576≤(slopeLo (zMid 46) 2 (28498 / 28551:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_47 : (-399441:ℝ)/1048576≤normalizedSlope (zMid 47:ℝ) ∧
    normalizedSlope (zMid 47:ℝ)≤(-399403:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 47)) (k:=2) (r:=(1042 / 1159:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-399441:ℚ)/1048576≤slopeLo (zMid 47) 2 (1042 / 1159:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 47) 2 (1042 / 1159:ℚ)≤(-399403:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-399441:ℝ)/1048576≤(slopeLo (zMid 47) 2 (1042 / 1159:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_48 : (-423094:ℝ)/1048576≤normalizedSlope (zMid 48:ℝ) ∧
    normalizedSlope (zMid 48:ℝ)≤(-423051:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 48)) (k:=2) (r:=(23618 / 29391:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-423094:ℚ)/1048576≤slopeLo (zMid 48) 2 (23618 / 29391:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 48) 2 (23618 / 29391:ℚ)≤(-423051:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-423094:ℝ)/1048576≤(slopeLo (zMid 48) 2 (23618 / 29391:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_49 : (-446838:ℝ)/1048576≤normalizedSlope (zMid 49:ℝ) ∧
    normalizedSlope (zMid 49:ℝ)≤(-446789:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 49)) (k:=2) (r:=(21202 / 29799:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-446838:ℚ)/1048576≤slopeLo (zMid 49) 2 (21202 / 29799:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 49) 2 (21202 / 29799:ℚ)≤(-446789:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-446838:ℝ)/1048576≤(slopeLo (zMid 49) 2 (21202 / 29799:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_50 : (-470617:ℝ)/1048576≤normalizedSlope (zMid 50:ℝ) ∧
    normalizedSlope (zMid 50:ℝ)≤(-470561:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 50)) (k:=2) (r:=(18802 / 30199:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-470617:ℚ)/1048576≤slopeLo (zMid 50) 2 (18802 / 30199:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 50) 2 (18802 / 30199:ℚ)≤(-470561:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-470617:ℝ)/1048576≤(slopeLo (zMid 50) 2 (18802 / 30199:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_51 : (-494381:ℝ)/1048576≤normalizedSlope (zMid 51:ℝ) ∧
    normalizedSlope (zMid 51:ℝ)≤(-494317:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 51)) (k:=2) (r:=(16418 / 30591:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-494381:ℚ)/1048576≤slopeLo (zMid 51) 2 (16418 / 30591:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 51) 2 (16418 / 30591:ℚ)≤(-494317:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-494381:ℝ)/1048576≤(slopeLo (zMid 51) 2 (16418 / 30591:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_52 : (-518082:ℝ)/1048576≤normalizedSlope (zMid 52:ℝ) ∧
    normalizedSlope (zMid 52:ℝ)≤(-518011:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 52)) (k:=2) (r:=(562 / 1239:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-518082:ℚ)/1048576≤slopeLo (zMid 52) 2 (562 / 1239:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 52) 2 (562 / 1239:ℚ)≤(-518011:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-518082:ℝ)/1048576≤(slopeLo (zMid 52) 2 (562 / 1239:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_53 : (-541677:ℝ)/1048576≤normalizedSlope (zMid 53:ℝ) ∧
    normalizedSlope (zMid 53:ℝ)≤(-541598:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 53)) (k:=2) (r:=(11698 / 31351:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-541677:ℚ)/1048576≤slopeLo (zMid 53) 2 (11698 / 31351:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 53) 2 (11698 / 31351:ℚ)≤(-541598:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-541677:ℝ)/1048576≤(slopeLo (zMid 53) 2 (11698 / 31351:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_54 : (-565127:ℝ)/1048576≤normalizedSlope (zMid 54:ℝ) ∧
    normalizedSlope (zMid 54:ℝ)≤(-565039:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 54)) (k:=2) (r:=(9362 / 31719:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-565127:ℚ)/1048576≤slopeLo (zMid 54) 2 (9362 / 31719:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 54) 2 (9362 / 31719:ℚ)≤(-565039:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-565127:ℝ)/1048576≤(slopeLo (zMid 54) 2 (9362 / 31719:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_55 : (-588395:ℝ)/1048576≤normalizedSlope (zMid 55:ℝ) ∧
    normalizedSlope (zMid 55:ℝ)≤(-588298:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 55)) (k:=2) (r:=(7042 / 32079:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-588395:ℚ)/1048576≤slopeLo (zMid 55) 2 (7042 / 32079:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 55) 2 (7042 / 32079:ℚ)≤(-588298:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-588395:ℝ)/1048576≤(slopeLo (zMid 55) 2 (7042 / 32079:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_56 : (-611450:ℝ)/1048576≤normalizedSlope (zMid 56:ℝ) ∧
    normalizedSlope (zMid 56:ℝ)≤(-611344:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 56)) (k:=2) (r:=(4738 / 32431:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-611450:ℚ)/1048576≤slopeLo (zMid 56) 2 (4738 / 32431:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 56) 2 (4738 / 32431:ℚ)≤(-611344:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-611450:ℝ)/1048576≤(slopeLo (zMid 56) 2 (4738 / 32431:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_57 : (-634263:ℝ)/1048576≤normalizedSlope (zMid 57:ℝ) ∧
    normalizedSlope (zMid 57:ℝ)≤(-634146:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 57)) (k:=2) (r:=(98 / 1311:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-634263:ℚ)/1048576≤slopeLo (zMid 57) 2 (98 / 1311:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 57) 2 (98 / 1311:ℚ)≤(-634146:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-634263:ℝ)/1048576≤(slopeLo (zMid 57) 2 (98 / 1311:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_58 : (-656807:ℝ)/1048576≤normalizedSlope (zMid 58:ℝ) ∧
    normalizedSlope (zMid 58:ℝ)≤(-656680:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 58)) (k:=2) (r:=(178 / 33111:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-656807:ℚ)/1048576≤slopeLo (zMid 58) 2 (178 / 33111:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 58) 2 (178 / 33111:ℚ)≤(-656680:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-656807:ℝ)/1048576≤(slopeLo (zMid 58) 2 (178 / 33111:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_59 : (-679091:ℝ)/1048576≤normalizedSlope (zMid 59:ℝ) ∧
    normalizedSlope (zMid 59:ℝ)≤(-679039:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 59)) (k:=1) (r:=(31361 / 33439:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-679091:ℚ)/1048576≤slopeLo (zMid 59) 1 (31361 / 33439:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 59) 1 (31361 / 33439:ℚ)≤(-679039:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-679091:ℝ)/1048576≤(slopeLo (zMid 59) 1 (31361 / 33439:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

end EHReflect.Resolution.K497