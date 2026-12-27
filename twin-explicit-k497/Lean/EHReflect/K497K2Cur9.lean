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
theorem cur_180 (x : ℝ) (hl : (180:ℝ)/200≤x) (hu : x≤(181:ℝ)/200) :
    |turnPoly x|≤(25:ℝ)/10 := by
  have h := (turnBox9 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_181 (x : ℝ) (hl : (181:ℝ)/200≤x) (hu : x≤(182:ℝ)/200) :
    |turnPoly x|≤(25:ℝ)/10 := by
  have h := (turnBox9 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_182 (x : ℝ) (hl : (182:ℝ)/200≤x) (hu : x≤(183:ℝ)/200) :
    |turnPoly x|≤(14:ℝ)/10 := by
  have h := (turnBox8 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_183 (x : ℝ) (hl : (183:ℝ)/200≤x) (hu : x≤(184:ℝ)/200) :
    |turnPoly x|≤(14:ℝ)/10 := by
  have h := (turnBox8 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_184 (x : ℝ) (hl : (184:ℝ)/200≤x) (hu : x≤(185:ℝ)/200) :
    |turnPoly x|≤(6:ℝ)/10 := by
  have h := (turnBox7 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_185 (x : ℝ) (hl : (185:ℝ)/200≤x) (hu : x≤(186:ℝ)/200) :
    |turnPoly x|≤(6:ℝ)/10 := by
  have h := (turnBox7 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_186 (x : ℝ) (hl : (186:ℝ)/200≤x) (hu : x≤(187:ℝ)/200) :
    |turnPoly x|≤(2:ℝ)/10 := by
  have h := (turnBox6 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_187 (x : ℝ) (hl : (187:ℝ)/200≤x) (hu : x≤(188:ℝ)/200) :
    |turnPoly x|≤(2:ℝ)/10 := by
  have h := (turnBox6 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_188 (x : ℝ) (hl : (188:ℝ)/200≤x) (hu : x≤(189:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox5 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_189 (x : ℝ) (hl : (189:ℝ)/200≤x) (hu : x≤(190:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox5 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_190 (x : ℝ) (hl : (190:ℝ)/200≤x) (hu : x≤(191:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox4 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_191 (x : ℝ) (hl : (191:ℝ)/200≤x) (hu : x≤(192:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox4 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_192 (x : ℝ) (hl : (192:ℝ)/200≤x) (hu : x≤(193:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox3 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_193 (x : ℝ) (hl : (193:ℝ)/200≤x) (hu : x≤(194:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox3 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_194 (x : ℝ) (hl : (194:ℝ)/200≤x) (hu : x≤(195:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox2 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_195 (x : ℝ) (hl : (195:ℝ)/200≤x) (hu : x≤(196:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox2 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_196 (x : ℝ) (hl : (196:ℝ)/200≤x) (hu : x≤(197:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBoxTail (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_197 (x : ℝ) (hl : (197:ℝ)/200≤x) (hu : x≤(198:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBoxTail (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_198 (x : ℝ) (hl : (198:ℝ)/200≤x) (hu : x≤(199:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBoxTail (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_199 (x : ℝ) (hl : (199:ℝ)/200≤x) (hu : x≤(200:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBoxTail (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
end EHReflect.Resolution.K497