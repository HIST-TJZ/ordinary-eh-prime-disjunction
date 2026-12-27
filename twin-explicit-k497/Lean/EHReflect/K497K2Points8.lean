import EHReflect.K497K2SlopeData
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Interval
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem slope_160 : (-903927:ℝ)/1048576≤normalizedSlope (zMid 160:ℝ) ∧
    normalizedSlope (zMid 160:ℝ)≤(-903884:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 160)) (k:=3) (r:=(20723 / 25359:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-903927:ℚ)/1048576≤slopeLo (zMid 160) 3 (20723 / 25359:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 160) 3 (20723 / 25359:ℚ)≤(-903884:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-903927:ℝ)/1048576≤(slopeLo (zMid 160) 3 (20723 / 25359:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_161 : (-874587:ℝ)/1048576≤normalizedSlope (zMid 161:ℝ) ∧
    normalizedSlope (zMid 161:ℝ)≤(-874552:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 161)) (k:=3) (r:=(23787 / 24871:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-874587:ℚ)/1048576≤slopeLo (zMid 161) 3 (23787 / 24871:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 161) 3 (23787 / 24871:ℚ)≤(-874552:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-874587:ℝ)/1048576≤(slopeLo (zMid 161) 3 (23787 / 24871:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_162 : (-845555:ℝ)/1048576≤normalizedSlope (zMid 162:ℝ) ∧
    normalizedSlope (zMid 162:ℝ)≤(-845481:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 162)) (k:=4) (r:=(4 / 39:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-845555:ℚ)/1048576≤slopeLo (zMid 162) 4 (4 / 39:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 162) 4 (4 / 39:ℚ)≤(-845481:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-845555:ℝ)/1048576≤(slopeLo (zMid 162) 4 (4 / 39:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_163 : (-817044:ℝ)/1048576≤normalizedSlope (zMid 163:ℝ) ∧
    normalizedSlope (zMid 163:ℝ)≤(-816986:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 163)) (k:=4) (r:=(6116 / 23871:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-817044:ℚ)/1048576≤slopeLo (zMid 163) 4 (6116 / 23871:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 163) 4 (6116 / 23871:ℚ)≤(-816986:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-817044:ℝ)/1048576≤(slopeLo (zMid 163) 4 (6116 / 23871:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_164 : (-789196:ℝ)/1048576≤normalizedSlope (zMid 164:ℝ) ∧
    normalizedSlope (zMid 164:ℝ)≤(-789151:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 164)) (k:=4) (r:=(9764 / 23359:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-789196:ℚ)/1048576≤slopeLo (zMid 164) 4 (9764 / 23359:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 164) 4 (9764 / 23359:ℚ)≤(-789151:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-789196:ℝ)/1048576≤(slopeLo (zMid 164) 4 (9764 / 23359:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_165 : (-762173:ℝ)/1048576≤normalizedSlope (zMid 165:ℝ) ∧
    normalizedSlope (zMid 165:ℝ)≤(-762138:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 165)) (k:=4) (r:=(13444 / 22839:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-762173:ℚ)/1048576≤slopeLo (zMid 165) 4 (13444 / 22839:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 165) 4 (13444 / 22839:ℚ)≤(-762138:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-762173:ℝ)/1048576≤(slopeLo (zMid 165) 4 (13444 / 22839:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_166 : (-736137:ℝ)/1048576≤normalizedSlope (zMid 166:ℝ) ∧
    normalizedSlope (zMid 166:ℝ)≤(-736111:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 166)) (k:=4) (r:=(17156 / 22311:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-736137:ℚ)/1048576≤slopeLo (zMid 166) 4 (17156 / 22311:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 166) 4 (17156 / 22311:ℚ)≤(-736111:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-736137:ℝ)/1048576≤(slopeLo (zMid 166) 4 (17156 / 22311:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_167 : (-711245:ℝ)/1048576≤normalizedSlope (zMid 167:ℝ) ∧
    normalizedSlope (zMid 167:ℝ)≤(-711226:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 167)) (k:=4) (r:=(836 / 871:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-711245:ℚ)/1048576≤slopeLo (zMid 167) 4 (836 / 871:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 167) 4 (836 / 871:ℚ)≤(-711226:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-711245:ℝ)/1048576≤(slopeLo (zMid 167) 4 (836 / 871:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_168 : (-687620:ℝ)/1048576≤normalizedSlope (zMid 168:ℝ) ∧
    normalizedSlope (zMid 168:ℝ)≤(-687584:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 168)) (k:=5) (r:=(3445 / 21231:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-687620:ℚ)/1048576≤slopeLo (zMid 168) 5 (3445 / 21231:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 168) 5 (3445 / 21231:ℚ)≤(-687584:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-687620:ℝ)/1048576≤(slopeLo (zMid 168) 5 (3445 / 21231:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_169 : (-665428:ℝ)/1048576≤normalizedSlope (zMid 169:ℝ) ∧
    normalizedSlope (zMid 169:ℝ)≤(-665402:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 169)) (k:=5) (r:=(7805 / 20679:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-665428:ℚ)/1048576≤slopeLo (zMid 169) 5 (7805 / 20679:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 169) 5 (7805 / 20679:ℚ)≤(-665402:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-665428:ℝ)/1048576≤(slopeLo (zMid 169) 5 (7805 / 20679:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_170 : (-644780:ℝ)/1048576≤normalizedSlope (zMid 170:ℝ) ∧
    normalizedSlope (zMid 170:ℝ)≤(-644762:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 170)) (k:=5) (r:=(12205 / 20119:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-644780:ℚ)/1048576≤slopeLo (zMid 170) 5 (12205 / 20119:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 170) 5 (12205 / 20119:ℚ)≤(-644762:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-644780:ℝ)/1048576≤(slopeLo (zMid 170) 5 (12205 / 20119:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_171 : (-625780:ℝ)/1048576≤normalizedSlope (zMid 171:ℝ) ∧
    normalizedSlope (zMid 171:ℝ)≤(-625768:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 171)) (k:=5) (r:=(16645 / 19551:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-625780:ℚ)/1048576≤slopeLo (zMid 171) 5 (16645 / 19551:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 171) 5 (16645 / 19551:ℚ)≤(-625768:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-625780:ℝ)/1048576≤(slopeLo (zMid 171) 5 (16645 / 19551:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_172 : (-608501:ℝ)/1048576≤normalizedSlope (zMid 172:ℝ) ∧
    normalizedSlope (zMid 172:ℝ)≤(-608481:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 172)) (k:=6) (r:=(86 / 759:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-608501:ℚ)/1048576≤slopeLo (zMid 172) 6 (86 / 759:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 172) 6 (86 / 759:ℚ)≤(-608481:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-608501:ℝ)/1048576≤(slopeLo (zMid 172) 6 (86 / 759:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_173 : (-593007:ℝ)/1048576≤normalizedSlope (zMid 173:ℝ) ∧
    normalizedSlope (zMid 173:ℝ)≤(-592994:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 173)) (k:=6) (r:=(7254 / 18391:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-593007:ℚ)/1048576≤slopeLo (zMid 173) 6 (7254 / 18391:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 173) 6 (7254 / 18391:ℚ)≤(-592994:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-593007:ℝ)/1048576≤(slopeLo (zMid 173) 6 (7254 / 18391:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_174 : (-579322:ℝ)/1048576≤normalizedSlope (zMid 174:ℝ) ∧
    normalizedSlope (zMid 174:ℝ)≤(-579314:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 174)) (k:=6) (r:=(12406 / 17799:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-579322:ℚ)/1048576≤slopeLo (zMid 174) 6 (12406 / 17799:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 174) 6 (12406 / 17799:ℚ)≤(-579314:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-579322:ℝ)/1048576≤(slopeLo (zMid 174) 6 (12406 / 17799:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_175 : (-567440:ℝ)/1048576≤normalizedSlope (zMid 175:ℝ) ∧
    normalizedSlope (zMid 175:ℝ)≤(-567428:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 175)) (k:=7) (r:=(407 / 17199:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-567440:ℚ)/1048576≤slopeLo (zMid 175) 7 (407 / 17199:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 175) 7 (407 / 17199:ℚ)≤(-567428:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-567440:ℝ)/1048576≤(slopeLo (zMid 175) 7 (407 / 17199:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_176 : (-557322:ℝ)/1048576≤normalizedSlope (zMid 176:ℝ) ∧
    normalizedSlope (zMid 176:ℝ)≤(-557316:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 176)) (k:=7) (r:=(6263 / 16591:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-557322:ℚ)/1048576≤slopeLo (zMid 176) 7 (6263 / 16591:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 176) 7 (6263 / 16591:ℚ)≤(-557316:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-557322:ℝ)/1048576≤(slopeLo (zMid 176) 7 (6263 / 16591:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_177 : (-548897:ℝ)/1048576≤normalizedSlope (zMid 177:ℝ) ∧
    normalizedSlope (zMid 177:ℝ)≤(-548893:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 177)) (k:=7) (r:=(487 / 639:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-548897:ℚ)/1048576≤slopeLo (zMid 177) 7 (487 / 639:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 177) 7 (487 / 639:ℚ)≤(-548893:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-548897:ℝ)/1048576≤(slopeLo (zMid 177) 7 (487 / 639:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_178 : (-542057:ℝ)/1048576≤normalizedSlope (zMid 178:ℝ) ∧
    normalizedSlope (zMid 178:ℝ)≤(-542052:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 178)) (k:=8) (r:=(2792 / 15351:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-542057:ℚ)/1048576≤slopeLo (zMid 178) 8 (2792 / 15351:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 178) 8 (2792 / 15351:ℚ)≤(-542052:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-542057:ℝ)/1048576≤(slopeLo (zMid 178) 8 (2792 / 15351:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

theorem slope_179 : (-536665:ℝ)/1048576≤normalizedSlope (zMid 179:ℝ) ∧
    normalizedSlope (zMid 179:ℝ)≤(-536662:ℝ)/1048576 := by
  have h := slope_data_bound (z:=(zMid 179)) (k:=8) (r:=(9448 / 14719:ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hL : (-536665:ℚ)/1048576≤slopeLo (zMid 179) 8 (9448 / 14719:ℚ) := by decide +kernel
  have hU : slopeHi (zMid 179) 8 (9448 / 14719:ℚ)≤(-536662:ℚ)/1048576 := by decide +kernel
  exact ⟨(by have hl := (Rat.cast_le (K:=ℝ)).mpr hL; push_cast at hl; exact hl : (-536665:ℝ)/1048576≤(slopeLo (zMid 179) 8 (9448 / 14719:ℚ):ℝ)).trans h.1,
    h.2.trans (by have hu := (Rat.cast_le (K:=ℝ)).mpr hU; push_cast at hu; exact hu)⟩

end EHReflect.Resolution.K497