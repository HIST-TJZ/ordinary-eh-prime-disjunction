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
theorem cur_100 (x : ℝ) (hl : (100:ℝ)/200≤x) (hu : x≤(101:ℝ)/200) :
    |turnPoly x|≤(53:ℝ)/10 := by
  have h := (turnBox49 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_101 (x : ℝ) (hl : (101:ℝ)/200≤x) (hu : x≤(102:ℝ)/200) :
    |turnPoly x|≤(53:ℝ)/10 := by
  have h := (turnBox49 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_102 (x : ℝ) (hl : (102:ℝ)/200≤x) (hu : x≤(103:ℝ)/200) :
    |turnPoly x|≤(51:ℝ)/10 := by
  have h := (turnBox48 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_103 (x : ℝ) (hl : (103:ℝ)/200≤x) (hu : x≤(104:ℝ)/200) :
    |turnPoly x|≤(51:ℝ)/10 := by
  have h := (turnBox48 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_104 (x : ℝ) (hl : (104:ℝ)/200≤x) (hu : x≤(105:ℝ)/200) :
    |turnPoly x|≤(50:ℝ)/10 := by
  have h := (turnBox47 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_105 (x : ℝ) (hl : (105:ℝ)/200≤x) (hu : x≤(106:ℝ)/200) :
    |turnPoly x|≤(50:ℝ)/10 := by
  have h := (turnBox47 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_106 (x : ℝ) (hl : (106:ℝ)/200≤x) (hu : x≤(107:ℝ)/200) :
    |turnPoly x|≤(48:ℝ)/10 := by
  have h := (turnBox46 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_107 (x : ℝ) (hl : (107:ℝ)/200≤x) (hu : x≤(108:ℝ)/200) :
    |turnPoly x|≤(48:ℝ)/10 := by
  have h := (turnBox46 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_108 (x : ℝ) (hl : (108:ℝ)/200≤x) (hu : x≤(109:ℝ)/200) :
    |turnPoly x|≤(46:ℝ)/10 := by
  have h := (turnBox45 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_109 (x : ℝ) (hl : (109:ℝ)/200≤x) (hu : x≤(110:ℝ)/200) :
    |turnPoly x|≤(46:ℝ)/10 := by
  have h := (turnBox45 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_110 (x : ℝ) (hl : (110:ℝ)/200≤x) (hu : x≤(111:ℝ)/200) :
    |turnPoly x|≤(44:ℝ)/10 := by
  have h := (turnBox44 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_111 (x : ℝ) (hl : (111:ℝ)/200≤x) (hu : x≤(112:ℝ)/200) :
    |turnPoly x|≤(44:ℝ)/10 := by
  have h := (turnBox44 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_112 (x : ℝ) (hl : (112:ℝ)/200≤x) (hu : x≤(113:ℝ)/200) :
    |turnPoly x|≤(42:ℝ)/10 := by
  have h := (turnBox43 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_113 (x : ℝ) (hl : (113:ℝ)/200≤x) (hu : x≤(114:ℝ)/200) :
    |turnPoly x|≤(42:ℝ)/10 := by
  have h := (turnBox43 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_114 (x : ℝ) (hl : (114:ℝ)/200≤x) (hu : x≤(115:ℝ)/200) :
    |turnPoly x|≤(40:ℝ)/10 := by
  have h := (turnBox42 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_115 (x : ℝ) (hl : (115:ℝ)/200≤x) (hu : x≤(116:ℝ)/200) :
    |turnPoly x|≤(40:ℝ)/10 := by
  have h := (turnBox42 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_116 (x : ℝ) (hl : (116:ℝ)/200≤x) (hu : x≤(117:ℝ)/200) :
    |turnPoly x|≤(37:ℝ)/10 := by
  have h := (turnBox41 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_117 (x : ℝ) (hl : (117:ℝ)/200≤x) (hu : x≤(118:ℝ)/200) :
    |turnPoly x|≤(37:ℝ)/10 := by
  have h := (turnBox41 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_118 (x : ℝ) (hl : (118:ℝ)/200≤x) (hu : x≤(119:ℝ)/200) :
    |turnPoly x|≤(34:ℝ)/10 := by
  have h := (turnBox40 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_119 (x : ℝ) (hl : (119:ℝ)/200≤x) (hu : x≤(120:ℝ)/200) :
    |turnPoly x|≤(34:ℝ)/10 := by
  have h := (turnBox40 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
end EHReflect.Resolution.K497