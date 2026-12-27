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
theorem cur_120 (x : ℝ) (hl : (120:ℝ)/200≤x) (hu : x≤(121:ℝ)/200) :
    |turnPoly x|≤(30:ℝ)/10 := by
  have h := (turnBox39 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_121 (x : ℝ) (hl : (121:ℝ)/200≤x) (hu : x≤(122:ℝ)/200) :
    |turnPoly x|≤(30:ℝ)/10 := by
  have h := (turnBox39 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_122 (x : ℝ) (hl : (122:ℝ)/200≤x) (hu : x≤(123:ℝ)/200) :
    |turnPoly x|≤(26:ℝ)/10 := by
  have h := (turnBox38 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_123 (x : ℝ) (hl : (123:ℝ)/200≤x) (hu : x≤(124:ℝ)/200) :
    |turnPoly x|≤(26:ℝ)/10 := by
  have h := (turnBox38 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_124 (x : ℝ) (hl : (124:ℝ)/200≤x) (hu : x≤(125:ℝ)/200) :
    |turnPoly x|≤(22:ℝ)/10 := by
  have h := (turnBox37 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_125 (x : ℝ) (hl : (125:ℝ)/200≤x) (hu : x≤(126:ℝ)/200) :
    |turnPoly x|≤(22:ℝ)/10 := by
  have h := (turnBox37 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_126 (x : ℝ) (hl : (126:ℝ)/200≤x) (hu : x≤(127:ℝ)/200) :
    |turnPoly x|≤(24:ℝ)/10 := by
  have h := (turnBox36 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_127 (x : ℝ) (hl : (127:ℝ)/200≤x) (hu : x≤(128:ℝ)/200) :
    |turnPoly x|≤(24:ℝ)/10 := by
  have h := (turnBox36 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_128 (x : ℝ) (hl : (128:ℝ)/200≤x) (hu : x≤(129:ℝ)/200) :
    |turnPoly x|≤(31:ℝ)/10 := by
  have h := (turnBox35 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_129 (x : ℝ) (hl : (129:ℝ)/200≤x) (hu : x≤(130:ℝ)/200) :
    |turnPoly x|≤(31:ℝ)/10 := by
  have h := (turnBox35 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_130 (x : ℝ) (hl : (130:ℝ)/200≤x) (hu : x≤(131:ℝ)/200) :
    |turnPoly x|≤(38:ℝ)/10 := by
  have h := (turnBox34 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_131 (x : ℝ) (hl : (131:ℝ)/200≤x) (hu : x≤(132:ℝ)/200) :
    |turnPoly x|≤(38:ℝ)/10 := by
  have h := (turnBox34 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_132 (x : ℝ) (hl : (132:ℝ)/200≤x) (hu : x≤(133:ℝ)/200) :
    |turnPoly x|≤(47:ℝ)/10 := by
  have h := (turnBox33 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_133 (x : ℝ) (hl : (133:ℝ)/200≤x) (hu : x≤(134:ℝ)/200) :
    |turnPoly x|≤(47:ℝ)/10 := by
  have h := (turnBox33 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_134 (x : ℝ) (hl : (134:ℝ)/200≤x) (hu : x≤(135:ℝ)/200) :
    |turnPoly x|≤(56:ℝ)/10 := by
  have h := (turnBox32 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_135 (x : ℝ) (hl : (135:ℝ)/200≤x) (hu : x≤(136:ℝ)/200) :
    |turnPoly x|≤(56:ℝ)/10 := by
  have h := (turnBox32 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_136 (x : ℝ) (hl : (136:ℝ)/200≤x) (hu : x≤(137:ℝ)/200) :
    |turnPoly x|≤(65:ℝ)/10 := by
  have h := (turnBox31 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_137 (x : ℝ) (hl : (137:ℝ)/200≤x) (hu : x≤(138:ℝ)/200) :
    |turnPoly x|≤(65:ℝ)/10 := by
  have h := (turnBox31 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_138 (x : ℝ) (hl : (138:ℝ)/200≤x) (hu : x≤(139:ℝ)/200) :
    |turnPoly x|≤(75:ℝ)/10 := by
  have h := (turnBox30 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
theorem cur_139 (x : ℝ) (hl : (139:ℝ)/200≤x) (hu : x≤(140:ℝ)/200) :
    |turnPoly x|≤(75:ℝ)/10 := by
  have h := (turnBox30 (1-x) (by linarith only [hu]) (by linarith only [hl])).2
  rw [show 1-(1-x)=x by ring] at h
  linarith only [h]
end EHReflect.Resolution.K497