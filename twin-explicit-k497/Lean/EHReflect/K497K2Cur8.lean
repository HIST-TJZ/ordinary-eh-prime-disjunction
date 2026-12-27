import EHReflect.K497TurnBoxes0
import EHReflect.K497TurnBoxes1
import EHReflect.K497TurnBoxes2
import EHReflect.K497TurnBoxes3
import EHReflect.K497TurnBoxes4
import EHReflect.K497TurnBoxes5
import EHReflect.K497TurnBoxes6
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Interval
set_option maxHeartbeats 1000000
theorem cur_160 (x : ℝ) (hl : (160:ℝ)/200≤x) (hu : x≤(161:ℝ)/200) :
    |turnPoly x|≤(154:ℝ)/10 := by
  have h := (turnBox19 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_161 (x : ℝ) (hl : (161:ℝ)/200≤x) (hu : x≤(162:ℝ)/200) :
    |turnPoly x|≤(154:ℝ)/10 := by
  have h := (turnBox19 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_162 (x : ℝ) (hl : (162:ℝ)/200≤x) (hu : x≤(163:ℝ)/200) :
    |turnPoly x|≤(151:ℝ)/10 := by
  have h := (turnBox18 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_163 (x : ℝ) (hl : (163:ℝ)/200≤x) (hu : x≤(164:ℝ)/200) :
    |turnPoly x|≤(151:ℝ)/10 := by
  have h := (turnBox18 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_164 (x : ℝ) (hl : (164:ℝ)/200≤x) (hu : x≤(165:ℝ)/200) :
    |turnPoly x|≤(145:ℝ)/10 := by
  have h := (turnBox17 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_165 (x : ℝ) (hl : (165:ℝ)/200≤x) (hu : x≤(166:ℝ)/200) :
    |turnPoly x|≤(145:ℝ)/10 := by
  have h := (turnBox17 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_166 (x : ℝ) (hl : (166:ℝ)/200≤x) (hu : x≤(167:ℝ)/200) :
    |turnPoly x|≤(137:ℝ)/10 := by
  have h := (turnBox16 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_167 (x : ℝ) (hl : (167:ℝ)/200≤x) (hu : x≤(168:ℝ)/200) :
    |turnPoly x|≤(137:ℝ)/10 := by
  have h := (turnBox16 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_168 (x : ℝ) (hl : (168:ℝ)/200≤x) (hu : x≤(169:ℝ)/200) :
    |turnPoly x|≤(125:ℝ)/10 := by
  have h := (turnBox15 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_169 (x : ℝ) (hl : (169:ℝ)/200≤x) (hu : x≤(170:ℝ)/200) :
    |turnPoly x|≤(125:ℝ)/10 := by
  have h := (turnBox15 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_170 (x : ℝ) (hl : (170:ℝ)/200≤x) (hu : x≤(171:ℝ)/200) :
    |turnPoly x|≤(111:ℝ)/10 := by
  have h := (turnBox14 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_171 (x : ℝ) (hl : (171:ℝ)/200≤x) (hu : x≤(172:ℝ)/200) :
    |turnPoly x|≤(111:ℝ)/10 := by
  have h := (turnBox14 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_172 (x : ℝ) (hl : (172:ℝ)/200≤x) (hu : x≤(173:ℝ)/200) :
    |turnPoly x|≤(94:ℝ)/10 := by
  have h := (turnBox13 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_173 (x : ℝ) (hl : (173:ℝ)/200≤x) (hu : x≤(174:ℝ)/200) :
    |turnPoly x|≤(94:ℝ)/10 := by
  have h := (turnBox13 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_174 (x : ℝ) (hl : (174:ℝ)/200≤x) (hu : x≤(175:ℝ)/200) :
    |turnPoly x|≤(76:ℝ)/10 := by
  have h := (turnBox12 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_175 (x : ℝ) (hl : (175:ℝ)/200≤x) (hu : x≤(176:ℝ)/200) :
    |turnPoly x|≤(76:ℝ)/10 := by
  have h := (turnBox12 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_176 (x : ℝ) (hl : (176:ℝ)/200≤x) (hu : x≤(177:ℝ)/200) :
    |turnPoly x|≤(58:ℝ)/10 := by
  have h := (turnBox11 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_177 (x : ℝ) (hl : (177:ℝ)/200≤x) (hu : x≤(178:ℝ)/200) :
    |turnPoly x|≤(58:ℝ)/10 := by
  have h := (turnBox11 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_178 (x : ℝ) (hl : (178:ℝ)/200≤x) (hu : x≤(179:ℝ)/200) :
    |turnPoly x|≤(40:ℝ)/10 := by
  have h := (turnBox10 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_179 (x : ℝ) (hl : (179:ℝ)/200≤x) (hu : x≤(180:ℝ)/200) :
    |turnPoly x|≤(40:ℝ)/10 := by
  have h := (turnBox10 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
end EHReflect.Resolution.K497