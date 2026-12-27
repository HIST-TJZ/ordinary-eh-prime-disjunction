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
theorem cur_140 (x : ℝ) (hl : (140:ℝ)/200≤x) (hu : x≤(141:ℝ)/200) :
    |turnPoly x|≤(85:ℝ)/10 := by
  have h := (turnBox29 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_141 (x : ℝ) (hl : (141:ℝ)/200≤x) (hu : x≤(142:ℝ)/200) :
    |turnPoly x|≤(85:ℝ)/10 := by
  have h := (turnBox29 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_142 (x : ℝ) (hl : (142:ℝ)/200≤x) (hu : x≤(143:ℝ)/200) :
    |turnPoly x|≤(95:ℝ)/10 := by
  have h := (turnBox28 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_143 (x : ℝ) (hl : (143:ℝ)/200≤x) (hu : x≤(144:ℝ)/200) :
    |turnPoly x|≤(95:ℝ)/10 := by
  have h := (turnBox28 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_144 (x : ℝ) (hl : (144:ℝ)/200≤x) (hu : x≤(145:ℝ)/200) :
    |turnPoly x|≤(105:ℝ)/10 := by
  have h := (turnBox27 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_145 (x : ℝ) (hl : (145:ℝ)/200≤x) (hu : x≤(146:ℝ)/200) :
    |turnPoly x|≤(105:ℝ)/10 := by
  have h := (turnBox27 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_146 (x : ℝ) (hl : (146:ℝ)/200≤x) (hu : x≤(147:ℝ)/200) :
    |turnPoly x|≤(115:ℝ)/10 := by
  have h := (turnBox26 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_147 (x : ℝ) (hl : (147:ℝ)/200≤x) (hu : x≤(148:ℝ)/200) :
    |turnPoly x|≤(115:ℝ)/10 := by
  have h := (turnBox26 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_148 (x : ℝ) (hl : (148:ℝ)/200≤x) (hu : x≤(149:ℝ)/200) :
    |turnPoly x|≤(124:ℝ)/10 := by
  have h := (turnBox25 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_149 (x : ℝ) (hl : (149:ℝ)/200≤x) (hu : x≤(150:ℝ)/200) :
    |turnPoly x|≤(124:ℝ)/10 := by
  have h := (turnBox25 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_150 (x : ℝ) (hl : (150:ℝ)/200≤x) (hu : x≤(151:ℝ)/200) :
    |turnPoly x|≤(133:ℝ)/10 := by
  have h := (turnBox24 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_151 (x : ℝ) (hl : (151:ℝ)/200≤x) (hu : x≤(152:ℝ)/200) :
    |turnPoly x|≤(133:ℝ)/10 := by
  have h := (turnBox24 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_152 (x : ℝ) (hl : (152:ℝ)/200≤x) (hu : x≤(153:ℝ)/200) :
    |turnPoly x|≤(141:ℝ)/10 := by
  have h := (turnBox23 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_153 (x : ℝ) (hl : (153:ℝ)/200≤x) (hu : x≤(154:ℝ)/200) :
    |turnPoly x|≤(141:ℝ)/10 := by
  have h := (turnBox23 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_154 (x : ℝ) (hl : (154:ℝ)/200≤x) (hu : x≤(155:ℝ)/200) :
    |turnPoly x|≤(147:ℝ)/10 := by
  have h := (turnBox22 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_155 (x : ℝ) (hl : (155:ℝ)/200≤x) (hu : x≤(156:ℝ)/200) :
    |turnPoly x|≤(147:ℝ)/10 := by
  have h := (turnBox22 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_156 (x : ℝ) (hl : (156:ℝ)/200≤x) (hu : x≤(157:ℝ)/200) :
    |turnPoly x|≤(151:ℝ)/10 := by
  have h := (turnBox21 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_157 (x : ℝ) (hl : (157:ℝ)/200≤x) (hu : x≤(158:ℝ)/200) :
    |turnPoly x|≤(151:ℝ)/10 := by
  have h := (turnBox21 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_158 (x : ℝ) (hl : (158:ℝ)/200≤x) (hu : x≤(159:ℝ)/200) :
    |turnPoly x|≤(154:ℝ)/10 := by
  have h := (turnBox20 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_159 (x : ℝ) (hl : (159:ℝ)/200≤x) (hu : x≤(160:ℝ)/200) :
    |turnPoly x|≤(154:ℝ)/10 := by
  have h := (turnBox20 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
end EHReflect.Resolution.K497