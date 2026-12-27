import EHReflect.K497K2SlopeData
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Interval
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem slope_20 : (-5469:ℝ)/1048576≤normalizedSlope (zMid 20:ℝ) ∧
    normalizedSlope (zMid 20:ℝ)≤(-5467:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 20)) (k:=8) (r:=(9448 / 14719:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-5469:ℚ)/1048576≤slopeLo (zMid 20) 8 (9448 / 14719:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 20) 8 (9448 / 14719:ℚ)≤(-5467:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-5469:ℝ)/1048576≤(slopeLo (zMid 20) 8 (9448 / 14719:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_21 : (-7963:ℝ)/1048576≤normalizedSlope (zMid 21:ℝ) ∧
    normalizedSlope (zMid 21:ℝ)≤(-7960:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 21)) (k:=8) (r:=(2792 / 15351:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-7963:ℚ)/1048576≤slopeLo (zMid 21) 8 (2792 / 15351:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 21) 8 (2792 / 15351:ℚ)≤(-7960:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-7963:ℝ)/1048576≤(slopeLo (zMid 21) 8 (2792 / 15351:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_22 : (-11185:ℝ)/1048576≤normalizedSlope (zMid 22:ℝ) ∧
    normalizedSlope (zMid 22:ℝ)≤(-11183:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 22)) (k:=7) (r:=(487 / 639:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-11185:ℚ)/1048576≤slopeLo (zMid 22) 7 (487 / 639:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 22) 7 (487 / 639:ℚ)≤(-11183:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-11185:ℝ)/1048576≤(slopeLo (zMid 22) 7 (487 / 639:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_23 : (-15229:ℝ)/1048576≤normalizedSlope (zMid 23:ℝ) ∧
    normalizedSlope (zMid 23:ℝ)≤(-15225:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 23)) (k:=7) (r:=(6263 / 16591:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-15229:ℚ)/1048576≤slopeLo (zMid 23) 7 (6263 / 16591:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 23) 7 (6263 / 16591:ℚ)≤(-15225:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-15229:ℝ)/1048576≤(slopeLo (zMid 23) 7 (6263 / 16591:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_24 : (-20178:ℝ)/1048576≤normalizedSlope (zMid 24:ℝ) ∧
    normalizedSlope (zMid 24:ℝ)≤(-20172:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 24)) (k:=7) (r:=(407 / 17199:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-20178:ℚ)/1048576≤slopeLo (zMid 24) 7 (407 / 17199:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 24) 7 (407 / 17199:ℚ)≤(-20172:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-20178:ℝ)/1048576≤(slopeLo (zMid 24) 7 (407 / 17199:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_25 : (-26104:ℝ)/1048576≤normalizedSlope (zMid 25:ℝ) ∧
    normalizedSlope (zMid 25:ℝ)≤(-26099:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 25)) (k:=6) (r:=(12406 / 17799:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-26104:ℚ)/1048576≤slopeLo (zMid 25) 6 (12406 / 17799:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 25) 6 (12406 / 17799:ℚ)≤(-26099:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-26104:ℝ)/1048576≤(slopeLo (zMid 25) 6 (12406 / 17799:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_26 : (-33063:ℝ)/1048576≤normalizedSlope (zMid 26:ℝ) ∧
    normalizedSlope (zMid 26:ℝ)≤(-33057:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 26)) (k:=6) (r:=(7254 / 18391:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-33063:ℚ)/1048576≤slopeLo (zMid 26) 6 (7254 / 18391:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 26) 6 (7254 / 18391:ℚ)≤(-33057:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-33063:ℝ)/1048576≤(slopeLo (zMid 26) 6 (7254 / 18391:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_27 : (-41102:ℝ)/1048576≤normalizedSlope (zMid 27:ℝ) ∧
    normalizedSlope (zMid 27:ℝ)≤(-41092:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 27)) (k:=6) (r:=(86 / 759:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-41102:ℚ)/1048576≤slopeLo (zMid 27) 6 (86 / 759:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 27) 6 (86 / 759:ℚ)≤(-41092:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-41102:ℝ)/1048576≤(slopeLo (zMid 27) 6 (86 / 759:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_28 : (-50251:ℝ)/1048576≤normalizedSlope (zMid 28:ℝ) ∧
    normalizedSlope (zMid 28:ℝ)≤(-50245:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 28)) (k:=5) (r:=(16645 / 19551:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-50251:ℚ)/1048576≤slopeLo (zMid 28) 5 (16645 / 19551:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 28) 5 (16645 / 19551:ℚ)≤(-50245:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-50251:ℝ)/1048576≤(slopeLo (zMid 28) 5 (16645 / 19551:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_29 : (-60522:ℝ)/1048576≤normalizedSlope (zMid 29:ℝ) ∧
    normalizedSlope (zMid 29:ℝ)≤(-60513:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 29)) (k:=5) (r:=(12205 / 20119:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-60522:ℚ)/1048576≤slopeLo (zMid 29) 5 (12205 / 20119:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 29) 5 (12205 / 20119:ℚ)≤(-60513:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-60522:ℝ)/1048576≤(slopeLo (zMid 29) 5 (12205 / 20119:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_30 : (-71923:ℝ)/1048576≤normalizedSlope (zMid 30:ℝ) ∧
    normalizedSlope (zMid 30:ℝ)≤(-71910:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 30)) (k:=5) (r:=(7805 / 20679:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-71923:ℚ)/1048576≤slopeLo (zMid 30) 5 (7805 / 20679:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 30) 5 (7805 / 20679:ℚ)≤(-71910:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-71923:ℝ)/1048576≤(slopeLo (zMid 30) 5 (7805 / 20679:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_31 : (-84442:ℝ)/1048576≤normalizedSlope (zMid 31:ℝ) ∧
    normalizedSlope (zMid 31:ℝ)≤(-84423:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 31)) (k:=5) (r:=(3445 / 21231:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-84442:ℚ)/1048576≤slopeLo (zMid 31) 5 (3445 / 21231:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 31) 5 (3445 / 21231:ℚ)≤(-84423:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-84442:ℝ)/1048576≤(slopeLo (zMid 31) 5 (3445 / 21231:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_32 : (-98066:ℝ)/1048576≤normalizedSlope (zMid 32:ℝ) ∧
    normalizedSlope (zMid 32:ℝ)≤(-98056:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 32)) (k:=4) (r:=(836 / 871:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-98066:ℚ)/1048576≤slopeLo (zMid 32) 4 (836 / 871:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 32) 4 (836 / 871:ℚ)≤(-98056:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-98066:ℝ)/1048576≤(slopeLo (zMid 32) 4 (836 / 871:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_33 : (-112747:ℝ)/1048576≤normalizedSlope (zMid 33:ℝ) ∧
    normalizedSlope (zMid 33:ℝ)≤(-112734:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 33)) (k:=4) (r:=(17156 / 22311:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-112747:ℚ)/1048576≤slopeLo (zMid 33) 4 (17156 / 22311:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 33) 4 (17156 / 22311:ℚ)≤(-112734:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-112747:ℝ)/1048576≤(slopeLo (zMid 33) 4 (17156 / 22311:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_34 : (-128460:ℝ)/1048576≤normalizedSlope (zMid 34:ℝ) ∧
    normalizedSlope (zMid 34:ℝ)≤(-128442:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 34)) (k:=4) (r:=(13444 / 22839:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-128460:ℚ)/1048576≤slopeLo (zMid 34) 4 (13444 / 22839:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 34) 4 (13444 / 22839:ℚ)≤(-128442:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-128460:ℝ)/1048576≤(slopeLo (zMid 34) 4 (13444 / 22839:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_35 : (-145156:ℝ)/1048576≤normalizedSlope (zMid 35:ℝ) ∧
    normalizedSlope (zMid 35:ℝ)≤(-145131:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 35)) (k:=4) (r:=(9764 / 23359:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-145156:ℚ)/1048576≤slopeLo (zMid 35) 4 (9764 / 23359:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 35) 4 (9764 / 23359:ℚ)≤(-145131:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-145156:ℝ)/1048576≤(slopeLo (zMid 35) 4 (9764 / 23359:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_36 : (-162780:ℝ)/1048576≤normalizedSlope (zMid 36:ℝ) ∧
    normalizedSlope (zMid 36:ℝ)≤(-162748:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 36)) (k:=4) (r:=(6116 / 23871:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-162780:ℚ)/1048576≤slopeLo (zMid 36) 4 (6116 / 23871:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 36) 4 (6116 / 23871:ℚ)≤(-162748:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-162780:ℝ)/1048576≤(slopeLo (zMid 36) 4 (6116 / 23871:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_37 : (-181274:ℝ)/1048576≤normalizedSlope (zMid 37:ℝ) ∧
    normalizedSlope (zMid 37:ℝ)≤(-181233:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 37)) (k:=4) (r:=(4 / 39:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-181274:ℚ)/1048576≤slopeLo (zMid 37) 4 (4 / 39:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 37) 4 (4 / 39:ℚ)≤(-181233:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-181274:ℝ)/1048576≤(slopeLo (zMid 37) 4 (4 / 39:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_38 : (-200587:ℝ)/1048576≤normalizedSlope (zMid 38:ℝ) ∧
    normalizedSlope (zMid 38:ℝ)≤(-200567:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 38)) (k:=3) (r:=(23787 / 24871:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-200587:ℚ)/1048576≤slopeLo (zMid 38) 3 (23787 / 24871:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 38) 3 (23787 / 24871:ℚ)≤(-200567:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-200587:ℝ)/1048576≤(slopeLo (zMid 38) 3 (23787 / 24871:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_39 : (-220622:ℝ)/1048576≤normalizedSlope (zMid 39:ℝ) ∧
    normalizedSlope (zMid 39:ℝ)≤(-220598:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 39)) (k:=3) (r:=(20723 / 25359:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-220622:ℚ)/1048576≤slopeLo (zMid 39) 3 (20723 / 25359:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 39) 3 (20723 / 25359:ℚ)≤(-220598:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-220622:ℝ)/1048576≤(slopeLo (zMid 39) 3 (20723 / 25359:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

end EHReflect.Resolution.K497